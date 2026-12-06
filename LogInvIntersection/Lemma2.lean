import LogInvIntersection.Lemma1

set_option linter.style.header false

/-!
# Lemma2 : 보조정리 3 (h′ 의 식, 그리고 s 의 모양)

  (1) H'(x) = m² exp(-m S(x)) - 1          ( = a^(s(x) - 2L) - 1 )
  (2) S(x) ≥ 1/m + L  (x = L 에서 최솟값),  m ≤ e 이면 S(x) ≥ 2L
-/

open Set

noncomputable section

namespace LogInv

/-! ### (1) 도함수 -/

lemma hasDerivAt_S (m x : ℝ) :
    HasDerivAt (S m) (Real.exp (-m * x) * (-m) + 1) x := by
  have h1 : HasDerivAt (fun x : ℝ => -m * x) (-m) x := by
    simpa using (hasDerivAt_id x).const_mul (-m)
  exact (h1.exp).add (hasDerivAt_id x)

lemma hasDerivAt_H (m x : ℝ) :
    HasDerivAt (H m) (m ^ 2 * Real.exp (-m * S m x) - 1) x := by
  have h1 : HasDerivAt (fun x : ℝ => -m * x) (-m) x := by
    simpa using (hasDerivAt_id x).const_mul (-m)
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-m * x)) (Real.exp (-m * x) * (-m)) x :=
    h1.exp
  have h3 : HasDerivAt (fun x : ℝ => -m * Real.exp (-m * x))
      (-m * (Real.exp (-m * x) * (-m))) x := h2.const_mul (-m)
  have h4 := h3.exp
  have h5 := h4.sub (hasDerivAt_id x)
  refine h5.congr_deriv ?_
  simp only [S, mul_add, Real.exp_add]
  ring

/-! ### (2) S 의 모양 -/

lemma S_decomp {m : ℝ} (hm : 0 < m) (x : ℝ) :
    S m x = 1 / m * Real.exp (-m * (x - L m)) + x := by
  have h : -m * x = -Real.log m + (-m * (x - L m)) := by
    rw [← mul_L hm]
    ring
  unfold S
  rw [h, Real.exp_add, Real.exp_neg, Real.exp_log hm]
  ring

/-- S 의 최솟값 (접선 부등식 e^u ≥ u + 1) -/
lemma S_lower {m : ℝ} (hm : 0 < m) (x : ℝ) : 1 / m + L m ≤ S m x := by
  have hm0 : m ≠ 0 := hm.ne'
  have h2 := Real.add_one_le_exp (-m * (x - L m))
  have h3 : 1 / m * (-m * (x - L m) + 1) ≤ 1 / m * Real.exp (-m * (x - L m)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : 1 / m * (-m * (x - L m) + 1) = -(x - L m) + 1 / m := by
    field_simp
  rw [S_decomp hm x]
  linarith

lemma S_lower_strict {m : ℝ} (hm : 0 < m) {x : ℝ} (hx : x ≠ L m) :
    1 / m + L m < S m x := by
  have hm0 : m ≠ 0 := hm.ne'
  have hne : -m * (x - L m) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 hm.ne') (sub_ne_zero.2 hx)
  have h2 := Real.add_one_lt_exp hne
  have h3 : 1 / m * (-m * (x - L m) + 1) < 1 / m * Real.exp (-m * (x - L m)) :=
    mul_lt_mul_of_pos_left h2 (by positivity)
  have h4 : 1 / m * (-m * (x - L m) + 1) = -(x - L m) + 1 / m := by
    field_simp
  rw [S_decomp hm x]
  linarith

lemma L_le_inv {m : ℝ} (hm : 0 < m) (hmle : m ≤ Real.exp 1) : L m ≤ 1 / m := by
  have hm0 : m ≠ 0 := hm.ne'
  have hlog : Real.log m ≤ 1 := (Real.log_le_iff_le_exp hm).2 hmle
  by_contra hc
  push Not at hc
  have h := mul_lt_mul_of_pos_left hc hm
  have e : m * (1 / m) = 1 := by field_simp
  rw [mul_L hm, e] at h
  linarith

lemma L_lt_inv {m : ℝ} (hm : 0 < m) (hlt : m < Real.exp 1) : L m < 1 / m := by
  have hm0 : m ≠ 0 := hm.ne'
  have hlog : Real.log m < 1 := (Real.log_lt_iff_lt_exp hm).2 hlt
  by_contra hc
  push Not at hc
  have h := mul_le_mul_of_nonneg_left hc hm.le
  have e : m * (1 / m) = 1 := by field_simp
  rw [mul_L hm, e] at h
  linarith

/-- m ≤ e 이면 S(x) ≥ 2L, 등호는 (x = L 이고 m = e) 일 때만 -/
lemma S_gt {m : ℝ} (hm : 0 < m) (hmle : m ≤ Real.exp 1) {x : ℝ}
    (hx : x ≠ L m ∨ m < Real.exp 1) : 2 * L m < S m x := by
  have h0 := L_le_inv hm hmle
  rcases hx with hx | hlt
  · have := S_lower_strict hm hx
    linarith
  · have h1 := S_lower hm x
    have h2 := L_lt_inv hm hlt
    linarith

/-- s > 2L 이면 H'(x) < 0 -/
lemma H'_neg {m : ℝ} (hm : 0 < m) {s : ℝ} (hs : 2 * L m < s) :
    m ^ 2 * Real.exp (-m * s) - 1 < 0 := by
  have hLm := mul_L hm
  have h1 : -m * s < -(2 * Real.log m) := by
    have := mul_lt_mul_of_pos_left hs hm
    linarith
  have h2 : Real.exp (-m * s) < Real.exp (-(2 * Real.log m)) := Real.exp_lt_exp.2 h1
  have h3 : Real.exp (-(2 * Real.log m)) = (m ^ 2)⁻¹ := by
    rw [Real.exp_neg, show (2 : ℝ) * Real.log m = Real.log m + Real.log m by ring,
      Real.exp_add, Real.exp_log hm]
    ring
  have h4 : m ^ 2 * Real.exp (-m * s) < 1 :=
    calc m ^ 2 * Real.exp (-m * s) < m ^ 2 * (m ^ 2)⁻¹ :=
          mul_lt_mul_of_pos_left (h2.trans_eq h3) (by positivity)
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hm.ne')
  linarith

end LogInv

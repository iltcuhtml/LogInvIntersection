import LogInvIntersection.Lemma2

set_option linter.style.header false

/-!
# Lemma3 : H 의 영점의 개수

  m > e  : 영점이 정확히 3개  (zeros_eq_three)
           - "많아야 3개" : 롤의 정리 두 번 (no_four_zeros)
           - "적어도 3개" : 네 점의 부호 + 사이값 정리 (three_zeros)
  m ≤ e  : H 가 순감소, 영점이 정확히 1개 (zeros_unique)
-/

open Set

noncomputable section

namespace LogInv

/-! ### 많아야 3개 -/

/-- 롤의 정리를 두 번 쓴다 : H 의 영점 4개 → H' 의 영점 3개 → S 가 같은 값을 3번
    → S' 의 영점 2개. 그런데 S' 은 순증가라서 모순. -/
lemma no_four_zeros {m : ℝ} (hm : 0 < m) {x₁ x₂ x₃ x₄ : ℝ}
    (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄)
    (z₁ : H m x₁ = 0) (z₂ : H m x₂ = 0) (z₃ : H m x₃ = 0) (z₄ : H m x₄ = 0) : False := by
  have rolleH : ∀ p q : ℝ, p < q → H m p = 0 → H m q = 0 →
      ∃ r ∈ Set.Ioo p q, m ^ 2 * Real.exp (-m * S m r) - 1 = 0 := by
    intro p q hpq hp hq
    exact exists_hasDerivAt_eq_zero
      (f' := fun x => m ^ 2 * Real.exp (-m * S m x) - 1) hpq
      (H_cont m).continuousOn (by rw [hp, hq]) (fun x _ => hasDerivAt_H m x)
  obtain ⟨r₁, hr₁, e₁⟩ := rolleH x₁ x₂ h12 z₁ z₂
  obtain ⟨r₂, hr₂, e₂⟩ := rolleH x₂ x₃ h23 z₂ z₃
  obtain ⟨r₃, hr₃, e₃⟩ := rolleH x₃ x₄ h34 z₃ z₄
  have hr12 : r₁ < r₂ := lt_trans hr₁.2 hr₂.1
  have hr23 : r₂ < r₃ := lt_trans hr₂.2 hr₃.1
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm.ne'
  have hm0 : -m ≠ 0 := neg_ne_zero.2 hm.ne'
  -- H' = 0 인 두 점에서 S 의 값이 같다
  have hSeq : ∀ r r' : ℝ, m ^ 2 * Real.exp (-m * S m r) - 1 = 0 →
      m ^ 2 * Real.exp (-m * S m r') - 1 = 0 → S m r = S m r' := by
    intro r r' h h'
    have a1 : m ^ 2 * Real.exp (-m * S m r) = m ^ 2 * Real.exp (-m * S m r') := by
      linarith
    have h1 : Real.exp (-m * S m r) = Real.exp (-m * S m r') := mul_left_cancel₀ hm2 a1
    have h2 : -m * S m r = -m * S m r' := Real.exp_injective h1
    exact mul_left_cancel₀ hm0 h2
  have rolleS : ∀ p q : ℝ, p < q → S m p = S m q →
      ∃ r ∈ Set.Ioo p q, Real.exp (-m * r) * (-m) + 1 = 0 := by
    intro p q hpq hpq'
    exact exists_hasDerivAt_eq_zero
      (f' := fun x => Real.exp (-m * x) * (-m) + 1) hpq
      (S_cont m).continuousOn hpq' (fun x _ => hasDerivAt_S m x)
  obtain ⟨q₁, hq₁, f₁⟩ := rolleS r₁ r₂ hr12 (hSeq r₁ r₂ e₁ e₂)
  obtain ⟨q₂, hq₂, f₂⟩ := rolleS r₂ r₃ hr23 (hSeq r₂ r₃ e₂ e₃)
  have hq : q₁ < q₂ := lt_trans hq₁.2 hq₂.1
  have g1 : Real.exp (-m * q₁) = Real.exp (-m * q₂) := by
    have : Real.exp (-m * q₁) * m = Real.exp (-m * q₂) * m := by linarith
    exact mul_right_cancel₀ hm.ne' this
  have g2 : -m * q₁ = -m * q₂ := Real.exp_injective g1
  have : q₁ = q₂ := mul_left_cancel₀ hm0 g2
  exact hq.ne this

/-! ### 적어도 3개 (m > e) -/

lemma log_lt_div_exp {m : ℝ} (hm : Real.exp 1 < m) : Real.log m < m / Real.exp 1 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hmpos : 0 < m := lt_trans he hm
  have h1 : 0 < m / Real.exp 1 := div_pos hmpos he
  have h2 : m / Real.exp 1 ≠ 1 := by
    intro h
    have : m = Real.exp 1 := (div_eq_one_iff_eq he.ne').1 h
    exact hm.ne' this
  have h3 := Real.log_lt_sub_one_of_pos h1 h2
  rw [Real.log_div hmpos.ne' he.ne', Real.log_exp] at h3
  linarith

lemma L_lt {m : ℝ} (hm : Real.exp 1 < m) : L m < Real.exp (-1) := by
  have hmpos : 0 < m := lt_trans (Real.exp_pos 1) hm
  have hlog := log_lt_div_exp hm
  have e : m / Real.exp 1 = m * Real.exp (-1) := by
    rw [Real.exp_neg]
    ring
  by_contra hc
  push Not at hc
  have := mul_le_mul_of_nonneg_left hc hmpos.le
  rw [mul_L hmpos] at this
  linarith

lemma H_zero {m : ℝ} (_hm : 0 < m) : 0 < H m 0 := by
  change 0 < Real.exp (-m * Real.exp (-m * 0)) - 0
  have := Real.exp_pos (-m * Real.exp (-m * 0))
  linarith

lemma H_one {m : ℝ} (_hm : 0 < m) : H m 1 < 0 := by
  change Real.exp (-m * Real.exp (-m * 1)) - 1 < 0
  have h1 : -m * Real.exp (-m * 1) < 0 := by
    have := mul_pos _hm (Real.exp_pos (-m * 1))
    linarith
  have := exp_lt_one h1
  linarith

lemma H_inv_neg {m : ℝ} (hm : Real.exp 1 < m) : H m (1 / m) < 0 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hmpos : 0 < m := lt_trans he hm
  have hm0 : m ≠ 0 := hmpos.ne'
  have h1 : Real.exp (-m * (1 / m)) = Real.exp (-1) := by
    congr 1
    field_simp
  have h2 : -m * Real.exp (-1) = -(m / Real.exp 1) := by
    rw [Real.exp_neg]
    ring
  change Real.exp (-m * Real.exp (-m * (1 / m))) - 1 / m < 0
  have key : Real.exp (-m * Real.exp (-m * (1 / m))) < 1 / m := by
    rw [h1, h2, Real.exp_neg, ← one_div, one_div_lt_one_div (Real.exp_pos _) hmpos]
    exact (Real.log_lt_iff_lt_exp hmpos).1 (log_lt_div_exp hm)
  linarith

lemma H_L_pos {m : ℝ} (hm : Real.exp 1 < m) : 0 < H m (L m) := by
  have hmpos : 0 < m := lt_trans (Real.exp_pos 1) hm
  have hm0 : m ≠ 0 := hmpos.ne'
  have h1 : -m * L m = -Real.log m := by
    rw [neg_mul, mul_L hmpos]
  have h2 : Real.exp (-m * L m) = 1 / m := by
    rw [h1, Real.exp_neg, Real.exp_log hmpos, one_div]
  have h3 : -m * (1 / m) = -1 := by
    field_simp
  change 0 < Real.exp (-m * Real.exp (-m * L m)) - L m
  rw [h2, h3]
  have := L_lt hm
  linarith

lemma three_zeros {m : ℝ} (hm : Real.exp 1 < m) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧ H m r₁ = 0 ∧ H m r₂ = 0 ∧ H m r₃ = 0 := by
  have hmpos : 0 < m := lt_trans (Real.exp_pos 1) hm
  have hm0 : m ≠ 0 := hmpos.ne'
  have hpos : 0 < 1 / m := one_div_pos.2 hmpos
  have hlog1 : 1 < Real.log m := (Real.lt_log_iff_exp_lt hmpos).2 hm
  have hlt1 : 1 / m < L m := by
    by_contra hc
    push Not at hc
    have h := mul_le_mul_of_nonneg_left hc hmpos.le
    have e : m * (1 / m) = 1 := by field_simp
    rw [mul_L hmpos, e] at h
    linarith
  have hlt2 : L m < 1 := by
    have h1 := L_lt hm
    have h2 : Real.exp (-1) < 1 := exp_lt_one (by norm_num)
    linarith
  -- (0, 1/m) : H(0) > 0 > H(1/m)
  have m1 : (0 : ℝ) ∈ H m '' Set.Ioo 0 (1 / m) :=
    intermediate_value_Ioo' hpos.le (H_cont m).continuousOn ⟨H_inv_neg hm, H_zero hmpos⟩
  -- (1/m, L) : H(1/m) < 0 < H(L)
  have m2 : (0 : ℝ) ∈ H m '' Set.Ioo (1 / m) (L m) :=
    intermediate_value_Ioo hlt1.le (H_cont m).continuousOn ⟨H_inv_neg hm, H_L_pos hm⟩
  -- (L, 1) : H(L) > 0 > H(1)
  have m3 : (0 : ℝ) ∈ H m '' Set.Ioo (L m) 1 :=
    intermediate_value_Ioo' hlt2.le (H_cont m).continuousOn ⟨H_one hmpos, H_L_pos hm⟩
  obtain ⟨r₁, hr₁, e₁⟩ := m1
  obtain ⟨r₂, hr₂, e₂⟩ := m2
  obtain ⟨r₃, hr₃, e₃⟩ := m3
  exact ⟨r₁, r₂, r₃, lt_trans hr₁.2 hr₂.1, lt_trans hr₂.2 hr₃.1, e₁, e₂, e₃⟩

/-- m > e 이면 H 의 영점 집합은 서로 다른 정확히 세 점 -/
theorem zeros_eq_three {m : ℝ} (hm : Real.exp 1 < m) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧ {x | H m x = 0} = {r₁, r₂, r₃} := by
  obtain ⟨r₁, r₂, r₃, h12, h23, z₁, z₂, z₃⟩ := three_zeros hm
  have hmpos : 0 < m := lt_trans (Real.exp_pos 1) hm
  refine ⟨r₁, r₂, r₃, h12, h23, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    by_contra hne
    push Not at hne
    obtain ⟨n1, n2, n3⟩ := hne
    rcases lt_or_gt_of_ne n1 with h1 | h1
    · exact no_four_zeros hmpos h1 h12 h23 hx z₁ z₂ z₃
    · rcases lt_or_gt_of_ne n2 with h2 | h2
      · exact no_four_zeros hmpos h1 h2 h23 z₁ hx z₂ z₃
      · rcases lt_or_gt_of_ne n3 with h3 | h3
        · exact no_four_zeros hmpos h12 h2 h3 z₁ z₂ hx z₃
        · exact no_four_zeros hmpos h12 h23 h3 z₁ z₂ z₃ hx
  · rintro (rfl | rfl | rfl) <;> assumption

/-! ### m ≤ e 일 때 H 는 순감소 -/

lemma H_anti_Icc {m : ℝ} (hm : 0 < m) (hmle : m ≤ Real.exp 1) {u v : ℝ} (huv : u < v)
    (hL : v ≤ L m ∨ L m ≤ u) : H m v < H m u := by
  have hanti : StrictAntiOn (H m) (Set.Icc u v) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc u v) (H_cont m).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_H m x).deriv]
    apply H'_neg hm
    have hxL : x ≠ L m := by
      rcases hL with h | h
      · exact ne_of_lt (lt_of_lt_of_le hx.2 h)
      · exact ne_of_gt (lt_of_le_of_lt h hx.1)
    exact S_gt hm hmle (Or.inl hxL)
  exact hanti (left_mem_Icc.2 huv.le) (right_mem_Icc.2 huv.le) huv

lemma H_strictAnti {m : ℝ} (hm : 0 < m) (hmle : m ≤ Real.exp 1) : StrictAnti (H m) := by
  intro p q hpq
  rcases le_or_gt q (L m) with h | h
  · exact H_anti_Icc hm hmle hpq (Or.inl h)
  · rcases le_or_gt (L m) p with h' | h'
    · exact H_anti_Icc hm hmle hpq (Or.inr h')
    · have a1 := H_anti_Icc hm hmle h' (Or.inl le_rfl)
      have a2 := H_anti_Icc hm hmle h (Or.inr le_rfl)
      exact lt_trans a2 a1

/-- m ≤ e 이면 H 의 영점은 정확히 하나 -/
theorem zeros_unique {m : ℝ} (hm : 0 < m) (hmle : m ≤ Real.exp 1) :
    ∃! x : ℝ, H m x = 0 := by
  have hanti := H_strictAnti hm hmle
  have hmem : (0 : ℝ) ∈ H m '' Set.Ioo 0 1 :=
    intermediate_value_Ioo' (by norm_num) (H_cont m).continuousOn ⟨H_one hm, H_zero hm⟩
  obtain ⟨x, _, hx0⟩ := hmem
  exact ⟨x, hx0, fun y hy => hanti.injective (hy.trans hx0.symm)⟩

end LogInv

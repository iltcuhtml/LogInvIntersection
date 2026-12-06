import LogInvIntersection.Lemma3

set_option linter.style.header false

/-!
# Main : 정리 A, 정리 B, 그리고 최종 결론

0 < a < 1 일 때 방정식 log_a x = a^x (x > 0) 의 해의 개수
  * a ≥ e^(-e) 이면 정확히 1개  (thmA)
  * a < e^(-e) 이면 정확히 3개  (thmB)
-/

open Set

noncomputable section

namespace LogInv

/-- 정리 B : a < e^(-e) 이면 해가 서로 다른 정확히 세 개 -/
theorem thmB {a : ℝ} (ha : 0 < a) (hlt : a < Real.exp (-Real.exp 1)) :
    ∃ x y z : ℝ, x < y ∧ y < z ∧ Sol a = {x, y, z} := by
  have ha1 : a < 1 :=
    lt_trans hlt (exp_lt_one (by have := Real.exp_pos 1; linarith))
  have hm : Real.exp 1 < -Real.log a := by
    have := (Real.log_lt_iff_lt_exp ha).2 hlt
    linarith
  obtain ⟨r₁, r₂, r₃, h12, h23, hset⟩ := zeros_eq_three hm
  refine ⟨r₁, r₂, r₃, h12, h23, ?_⟩
  ext x
  rw [mem_Sol_iff ha ha1]
  exact Set.ext_iff.1 hset x

/-- 정리 A : a ≥ e^(-e) 이면 해가 정확히 하나 -/
theorem thmA {a : ℝ} (hge : Real.exp (-Real.exp 1) ≤ a) (ha1 : a < 1) :
    ∃! x : ℝ, x ∈ Sol a := by
  have ha : 0 < a := lt_of_lt_of_le (Real.exp_pos _) hge
  have hm : 0 < -Real.log a := neg_pos.2 (Real.log_neg ha ha1)
  have hmle : -Real.log a ≤ Real.exp 1 := by
    have := (Real.le_log_iff_exp_le ha).2 hge
    linarith
  obtain ⟨x, hx, huniq⟩ := zeros_unique hm hmle
  exact ⟨x, (mem_Sol_iff ha ha1 x).2 hx,
    fun y hy => huniq y ((mem_Sol_iff ha ha1 y).1 hy)⟩

/-- 원래 목표 : 해가 유일하지 않은 a 가 존재한다 -/
theorem exists_not_unique :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ¬ ∃! x : ℝ, x ∈ Sol a := by
  obtain ⟨a₀, hpos, hlt⟩ : ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ < Real.exp (-Real.exp 1) :=
    ⟨Real.exp (-Real.exp 1) / 2, by positivity,
      by have := Real.exp_pos (-Real.exp 1); linarith⟩
  have ha1 : a₀ < 1 :=
    lt_trans hlt (exp_lt_one (by have := Real.exp_pos 1; linarith))
  refine ⟨a₀, hpos, ha1, ?_⟩
  obtain ⟨x, y, z, hxy, _, hS⟩ := thmB hpos hlt
  rintro ⟨w, _, hw⟩
  have hx : x ∈ Sol a₀ := by
    rw [hS]
    simp
  have hy : y ∈ Sol a₀ := by
    rw [hS]
    simp
  exact hxy.ne ((hw x hx).trans (hw y hy).symm)

end LogInv

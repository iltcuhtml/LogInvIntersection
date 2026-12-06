module

public import Mathlib

set_option linter.style.header false

/-!
# Lemma1 : 정의, 그리고 보조정리 2 (원래 문제 ↔ H(x) = 0)

m = -ln a (> 0) 로 매개변수를 바꿔서 쓴다.

  H m x = exp(-m * exp(-m x)) - x     ( = a^(a^x) - x )
  S m x = exp(-m x) + x               ( = 문서의 s(x) )
  L m   = ln m / m                    ( = 문서의 L = log_a α )
  Sol a = {x | 0 < x ∧ log_a x = a^x}
-/

@[expose] public section

open Set

noncomputable section

namespace LogInv

def H (m x : ℝ) : ℝ := Real.exp (-m * Real.exp (-m * x)) - x

def S (m x : ℝ) : ℝ := Real.exp (-m * x) + x

def L (m : ℝ) : ℝ := Real.log m / m

/-- 원래 문제의 해 집합 -/
def Sol (a : ℝ) : Set ℝ := {x | 0 < x ∧ Real.logb a x = a ^ x}

lemma exp_lt_one {x : ℝ} (hx : x < 0) : Real.exp x < 1 := by
  have h := Real.exp_lt_exp.2 hx
  rwa [Real.exp_zero] at h

lemma mul_L {m : ℝ} (hm : 0 < m) : m * L m = Real.log m := by
  have hm0 : m ≠ 0 := hm.ne'
  unfold L
  field_simp

lemma H_cont (m : ℝ) : Continuous (H m) := by
  change Continuous (fun x : ℝ => Real.exp (-m * Real.exp (-m * x)) - x)
  first
    | fun_prop

lemma S_cont (m : ℝ) : Continuous (S m) := by
  change Continuous (fun x : ℝ => Real.exp (-m * x) + x)
  first
    | fun_prop

/-- 보조정리 2 : x > 0 에서 log_a x = a^x ⇔ H(x) = 0 -/
lemma mem_Sol_iff {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (x : ℝ) :
    x ∈ Sol a ↔ H (-Real.log a) x = 0 := by
  have hl : Real.log a < 0 := Real.log_neg ha ha1
  have hl0 : Real.log a ≠ 0 := hl.ne
  have e1 : a ^ x = Real.exp (-(-Real.log a) * x) := by
    rw [Real.rpow_def_of_pos ha]
    congr 1
    ring
  have e2 : H (-Real.log a) x = Real.exp (Real.log a * a ^ x) - x := by
    unfold H
    rw [← e1, neg_neg]
  rw [e2]
  constructor
  · rintro ⟨hx, hlog⟩
    have h1 : Real.log x = Real.log a * a ^ x := by
      have h : Real.log x / Real.log a = a ^ x := hlog
      field_simp at h
      linarith
    have h2 : x = Real.exp (Real.log a * a ^ x) := by
      rw [← h1, Real.exp_log hx]
    rw [← h2]
    ring
  · intro h
    have h2 : x = Real.exp (Real.log a * a ^ x) := by linarith
    have hx : 0 < x := by
      rw [h2]
      exact Real.exp_pos _
    refine ⟨hx, ?_⟩
    have h3 : Real.log x = Real.log a * a ^ x :=
      calc Real.log x = Real.log (Real.exp (Real.log a * a ^ x)) := by rw [← h2]
        _ = Real.log a * a ^ x := Real.log_exp _
    change Real.log x / Real.log a = a ^ x
    rw [h3]
    field_simp

end LogInv

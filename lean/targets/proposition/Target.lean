import Mathlib

open Finset
open scoped BigOperators

/-- The rational array defined by Somos in OEIS A192763. Zero index cells are zero. -/
def granvikMertensArrayT (n k : ℕ) : ℚ :=
  if hz : n = 0 ∨ k = 0 then 0
  else if hs : n < k then granvikMertensArrayT k n
  else if hb : k = 1 then
    if hn : n ≤ 2 then n
    else
      (-granvikMertensArrayT (n - 1) 1 -
        ∑ i ∈ (Icc 2 (n - 1)).attach, granvikMertensArrayT n i) / (n + 1) + granvikMertensArrayT (n - 1) 1
  else if hi : k < n then granvikMertensArrayT k ((n - 1) % k + 1)
  else -∑ i ∈ (Icc 1 (n - 1)).attach, granvikMertensArrayT n i
termination_by 4 * max n k +
  if n < k then 3 else if n = k then 2 else if k = 1 then 1 else 0
decreasing_by
  all_goals simp_wf
  all_goals try (have := Nat.mod_lt (n - 1) (by omega : 0 < k))
  all_goals try (have := Finset.mem_Icc.mp i.property)
  all_goals split_ifs <;> omega

def wishpool_target_prop : Prop :=
    (∀ n : ℕ, 1 ≤ n → granvikMertensArrayT n n = (n : ℚ) * (ArithmeticFunction.moebius n : ℚ)) ∧
    (∀ k : ℕ, 2 ≤ k → granvikMertensArrayT 1 k =
      2 + ∑ j ∈ Icc 1 k, (ArithmeticFunction.moebius j : ℚ))

-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Arith.GranvikMertensArray

open Finset
open scoped BigOperators
open D5.S3.Arith.GranvikMertensArray (T)

/-- The frozen array and the upstream array satisfy the same well-founded recurrence. -/
private theorem granvikMertensArrayT_eq_upstream (n k : ℕ) :
    granvikMertensArrayT n k = T n k := by
  rw [granvikMertensArrayT.eq_def, T.eq_def]
  by_cases hz : n = 0 ∨ k = 0
  · simp only [hz, ↓reduceDIte]
  simp only [hz, ↓reduceDIte]
  by_cases hs : n < k
  · simpa only [hs, ↓reduceDIte] using granvikMertensArrayT_eq_upstream k n
  simp only [hs, ↓reduceDIte]
  by_cases hb : k = 1
  · simp only [hb, ↓reduceDIte]
    by_cases hn : n ≤ 2
    · simp only [hn, ↓reduceDIte]
    · simp only [hn, ↓reduceDIte]
      have hprev := granvikMertensArrayT_eq_upstream (n - 1) 1
      have hsum :
          (∑ i ∈ (Icc 2 (n - 1)).attach, granvikMertensArrayT n i) =
            ∑ i ∈ (Icc 2 (n - 1)).attach, T n i := by
        apply Finset.sum_congr rfl
        intro i _
        exact granvikMertensArrayT_eq_upstream n i
      rw [hprev, hsum]
  simp only [hb, ↓reduceDIte]
  by_cases hi : k < n
  · simpa only [hi, ↓reduceDIte] using
      granvikMertensArrayT_eq_upstream k ((n - 1) % k + 1)
  · simp only [hi, ↓reduceDIte]
    apply congrArg (fun value : ℚ => -value)
    apply Finset.sum_congr rfl
    intro i _
    exact granvikMertensArrayT_eq_upstream n i
termination_by 4 * max n k +
  if n < k then 3 else if n = k then 2 else if k = 1 then 1 else 0
decreasing_by
  all_goals simp_wf
  all_goals try (have := Nat.mod_lt (n - 1) (by omega : 0 < k))
  all_goals try (have := Finset.mem_Icc.mp i.property)
  all_goals split_ifs <;> omega

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  constructor
  · intro n hn
    rw [granvikMertensArrayT_eq_upstream]
    exact D5.S3.Arith.GranvikMertensArray.result.1 n hn
  · intro k hk
    rw [granvikMertensArrayT_eq_upstream]
    exact D5.S3.Arith.GranvikMertensArray.result.2 k hk

-- Prove2me | Theorems.hex_82.hex_92.Thm_PvsNP_width_two_affine_nonzero_iff_subset_sum_absent
-- name    : PvsNP.width_two_affine_nonzero_iff_subset_sum_absent
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T02:11:55.14514+00:00
-- url     : https://prove2.me/theorems/8292c0ca-86d0-51a6-aa7e-0fbe29068b68
-- title:
--   Universal nonzero in a width-two integer branching program encodes absence of an exact subset sum
-- statement:
--   Start with an integer state whose first component is the negative target and whose second component is one. Scan integer weights using one Boolean choice per item. If the bit is one, add the weight times the second component to the first using a two-by-two matrix. The first component is nonzero for every choice word if and only if no choice of items gives the target sum.
-- source:
--   Exact 0-1 knapsack as formulated in Richard Karp, Reducibility Among Combinatorial Problems, 1972, https://doi.org/10.1007/978-1-4684-2001-2_9 .

import Mathlib

theorem PvsNP.width_two_affine_nonzero_iff_subset_sum_absent (weights : List ℤ) (target : ℤ) :
    let selected := fun choice : ℤ × Bool => if choice.2 then choice.1 else 0
    let update := fun choice =>
      (!![1, selected choice; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ)
    (∀ bits : List Bool, bits.length = weights.length →
      ((weights.zip bits).foldl (fun v choice => (update choice).mulVec v) ![-target, 1]) 0 ≠ 0)
      ↔
    ¬ ∃ bits : List Bool, bits.length = weights.length ∧
      ((weights.zip bits).map selected).sum = target := by sorry

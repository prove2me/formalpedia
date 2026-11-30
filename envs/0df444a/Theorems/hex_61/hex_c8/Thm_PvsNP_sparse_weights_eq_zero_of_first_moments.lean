-- Prove2me | Theorems.hex_61.hex_c8.Thm_PvsNP_sparse_weights_eq_zero_of_first_moments
-- name    : PvsNP.sparse_weights_eq_zero_of_first_moments
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T21:13:58.925789+00:00
-- url     : https://prove2.me/theorems/61c8f9f8-66e3-5ebe-b5c4-dc5e94ea922d
-- title:
--   The first moments detect sparse weights on distinct field labels
-- statement:
--   Let a finite set of distinct field labels carry weights supported on at most k labels. If the sums of weight times label to power j vanish for every j from zero through k minus one, every weight is zero.
-- source:
--   Exact near-error filter for high rows in the dense binary witness format.

import Mathlib

theorem PvsNP.sparse_weights_eq_zero_of_first_moments {Index F : Type*}
    [Fintype Index] [Field F] [DecidableEq F] (label weight : Index → F)
    (distinct : Function.Injective label) (k : ℕ)
    (sparse : (Finset.univ.filter (fun i => weight i ≠ 0)).card ≤ k)
    (vanishes : ∀ j : ℕ, j < k → (∑ i : Index, weight i * label i ^ j) = 0) :
    weight = 0 := by sorry

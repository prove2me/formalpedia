-- Prove2me | Theorems.hex_c5.hex_a3.Thm_Erdos881_private_target_criterion
-- name    : Erdos881.private_target_criterion
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:30:19.623458+00:00
-- url     : https://prove2.me/theorems/c5a3d979-5314-5b26-b857-bac0d246e44f
-- title:
--   Private-target criterion
-- statement:
--   **Private-target criterion.** Let `A` be a basis of order `k` in which every element `a` has infinitely many private targets, integers that are not sums of `k + 1` elements of `A \ {a}`. Then `A` is minimal in the sense of Problem 881, and no infinite deletion leaves a basis of order `k + 1`. This is the mechanism of the known counterexamples for `k ≥ 3`.
--
--   _Role:_ a step towards Erdős Problem 881 (erdosproblems.com/881), which others settled in December 2026 (yes for k ≤ 2, no for k ≥ 3); this formalises the k = 1 case and the private-target reduction. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem881/Erdos881/Basic.lean#L106-L119

import Mathlib
import Definitions.hex_0a.hex_d2.Def_E881_Basic

open Filter
open Erdos881

theorem Erdos881.private_target_criterion {A : Set ℕ} {k : ℕ} (hA : IsAsymptoticAddBasisOfOrder A k)
    (hpriv : ∀ a ∈ A, {n | ¬ IsSumOf (A \ {a}) (k + 1) n}.Infinite) :
    IsMinimalAsymptoticAddBasisOfOrder k A ∧
      ¬ ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧ IsAsymptoticAddBasisOfOrder (A \ B) (k + 1) := by sorry

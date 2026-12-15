-- Prove2me | Theorems.hex_8a.hex_a9.Thm_Erdos128_not_denseOnHalves_of_hom_rotated
-- name    : Erdos128.not_denseOnHalves_of_hom_rotated
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:46:31.008408+00:00
-- url     : https://prove2.me/theorems/8aa9cce1-e6a0-51ce-a5ef-55aad633e409
-- title:
--   Reduce to a₁ ≤ a₄ by reflecting
-- statement:
--   Reduce to `a₁ ≤ a₄` by reflecting.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Blowup.lean#L171-L185

import Mathlib
import Definitions.hex_ca.hex_8f.Def_E128_Blowup

open Erdos128
open SimpleGraph Finset

theorem Erdos128.not_denseOnHalves_of_hom_rotated {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : G →g cycleGraph 5)
    (hmax : ∀ j, classCard f (j - 1) + classCard f (j + 1) ≤ classCard f (-1) + classCard f 1) :
    ¬ DenseOnHalves G := by sorry

-- Prove2me | Theorems.hex_8d.hex_3f.Thm_Stein2026BC_corollary_1_1_gt
-- name    : Stein2026BC.corollary_1_1_gt
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:01:43.618515+00:00
-- url     : https://prove2.me/theorems/8d3f14b7-7252-5931-b5b0-b3395f8f79d6
-- title:
--   Corollary 1.1: the smallest-set strategy beats 1/N
-- statement:
--   If P_k(A_k) < P_j(A_j) for every j != k, the strategy names A_k with probability greater than 1/N.
-- source:
--   J. D. Stein, The Blackwell-Cover Guessing Strategy for Arbitrary Probability Spaces - II, arXiv:2612.12502 (2026), Corollary 1.1

import Definitions.hex_f8.hex_18.Def_Stein2026BC_Defs
import Mathlib

namespace Stein2026BC

open Finset MeasureTheory Classical

theorem corollary_1_1_gt {N : ℕ} (hN : 2 ≤ N) {Ω : Fin N → Type*}
    [∀ j, MeasurableSpace (Ω j)] (P : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (P j)]
    (A : ∀ j, Set (Ω j)) (hA : ∀ j, MeasurableSet (A j)) (k : Fin N)
    (hmin : ∀ j, j ≠ k → (P k).real (A k) < (P j).real (A j)) :
    1 / (N : ℝ) < oneObsMinSuccess P A k := by
  sorry

end Stein2026BC

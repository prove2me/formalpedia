-- Prove2me | Theorems.hex_83.hex_25.Thm_Stein2026BC_theorem_1_gt
-- name    : Stein2026BC.theorem_1_gt
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:01:08.899045+00:00
-- url     : https://prove2.me/theorems/8325ba77-6e33-5876-8065-f3895f2b42b7
-- title:
--   Theorem 1: the strategy beats 1/N when A_k has the largest probability
-- statement:
--   If P_j(A_j) < P_k(A_k) for every j != k, the single-observation strategy names A_k with probability greater than 1/N.
-- source:
--   J. D. Stein, The Blackwell-Cover Guessing Strategy for Arbitrary Probability Spaces - II, arXiv:2612.12502 (2026), Theorem 1

import Definitions.hex_f8.hex_18.Def_Stein2026BC_Defs
import Mathlib

namespace Stein2026BC

open Finset MeasureTheory Classical

theorem theorem_1_gt {N : ℕ} (hN : 2 ≤ N) {Ω : Fin N → Type*} [∀ j, MeasurableSpace (Ω j)]
    (P : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (P j)] (A : ∀ j, Set (Ω j))
    (hA : ∀ j, MeasurableSet (A j)) (k : Fin N)
    (hmax : ∀ j, j ≠ k → (P j).real (A j) < (P k).real (A k)) :
    1 / (N : ℝ) < oneObsSuccess P A k := by
  sorry

end Stein2026BC

-- Prove2me | Theorems.hex_68.hex_41.Thm_Stein2026BC_theorem_1
-- name    : Stein2026BC.theorem_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:00:20.255755+00:00
-- url     : https://prove2.me/theorems/6841ba5d-2cf7-5575-9094-503f81a08609
-- title:
--   Theorem 1: success probability (1/N)(1 + P_k(A_k) - average of the others)
-- statement:
--   For N >= 2 sets A_j in arbitrary probability spaces, the single-observation strategy names A_k with probability (1/N)(1 + P_k(A_k) - (sum over j != k of P_j(A_j))/(N-1)).
-- source:
--   J. D. Stein, The Blackwell-Cover Guessing Strategy for Arbitrary Probability Spaces - II, arXiv:2612.12502 (2026), Theorem 1

import Definitions.hex_f8.hex_18.Def_Stein2026BC_Defs
import Mathlib

namespace Stein2026BC

open Finset MeasureTheory Classical

theorem theorem_1 {N : ℕ} (hN : 2 ≤ N) {Ω : Fin N → Type*} [∀ j, MeasurableSpace (Ω j)]
    (P : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (P j)] (A : ∀ j, Set (Ω j))
    (hA : ∀ j, MeasurableSet (A j)) (k : Fin N) :
    oneObsSuccess P A k =
      (1 / (N : ℝ)) * (1 + (P k).real (A k) -
        (∑ j ∈ univ.erase k, (P j).real (A j)) / ((N : ℝ) - 1)) := by
  sorry

end Stein2026BC

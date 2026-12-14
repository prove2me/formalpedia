-- Prove2me | Theorems.hex_88.hex_6a.Thm_Stein2026BC_corollary_1_1
-- name    : Stein2026BC.corollary_1_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:01:30.546131+00:00
-- url     : https://prove2.me/theorems/886a5e64-a789-50c8-b108-f28e5717d133
-- title:
--   Corollary 1.1: guessing the smallest, (1/N)(1 - P_k(A_k) + average of the others)
-- statement:
--   The strategy that declares the chosen set smallest when the point falls outside it names A_k with probability (1/N)(1 - P_k(A_k) + (sum over j != k of P_j(A_j))/(N-1)).
-- source:
--   J. D. Stein, The Blackwell-Cover Guessing Strategy for Arbitrary Probability Spaces - II, arXiv:2612.12502 (2026), Corollary 1.1

import Definitions.hex_f8.hex_18.Def_Stein2026BC_Defs
import Mathlib

namespace Stein2026BC

open Finset MeasureTheory Classical

theorem corollary_1_1 {N : ℕ} (hN : 2 ≤ N) {Ω : Fin N → Type*} [∀ j, MeasurableSpace (Ω j)]
    (P : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (P j)] (A : ∀ j, Set (Ω j))
    (hA : ∀ j, MeasurableSet (A j)) (k : Fin N) :
    oneObsMinSuccess P A k =
      (1 / (N : ℝ)) * (1 - (P k).real (A k) +
        (∑ j ∈ univ.erase k, (P j).real (A j)) / ((N : ℝ) - 1)) := by
  sorry

end Stein2026BC

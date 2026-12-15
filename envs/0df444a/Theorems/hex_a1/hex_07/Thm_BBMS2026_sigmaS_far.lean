-- Prove2me | Theorems.hex_a1.hex_07.Thm_BBMS2026_sigmaS_far
-- name    : BBMS2026.sigmaS_far
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T18:22:23.386889+00:00
-- url     : https://prove2.me/theorems/a1071e64-a8e8-53b2-8405-2836e7116860
-- title:
--   Distance verification: distinct S, S' give rows at distance >= d
-- statement:
--   For distinct d-subsets S, S' of {0,...,2d-1} there is a position x < 2d with |sigma_S(x) - sigma_S'(x)| >= d.
-- source:
--   J. Baker, S. Bereg, Z. Miller and I. H. Sudborough, On Formulas and Bounds for Chebyshev Permutation Arrays, arXiv:2612.20285 (2026), Proof of Theorem 5, Distance verification

import Definitions.hex_40.hex_64.Def_BBMS2026_Defs
import Mathlib

namespace BBMS2026

open Finset

theorem sigmaS_far (d : ℕ) (S T : Finset ℕ) (hS : S ⊆ Finset.range (2 * d))
    (hT : T ⊆ Finset.range (2 * d)) (hSc : S.card = d) (hTc : T.card = d) (hST : S ≠ T) :
    ∃ x < 2 * d, d ≤ Nat.dist (sigmaS d S x) (sigmaS d T x) := by
  sorry

end BBMS2026

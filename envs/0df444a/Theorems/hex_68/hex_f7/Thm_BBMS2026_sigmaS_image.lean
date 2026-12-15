-- Prove2me | Theorems.hex_68.hex_f7.Thm_BBMS2026_sigmaS_image
-- name    : BBMS2026.sigmaS_image
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T18:21:36.406577+00:00
-- url     : https://prove2.me/theorems/68f7d8ba-8193-5d89-8679-9a19ce8a021a
-- title:
--   sigma_S is a permutation of 1..2d
-- statement:
--   For a d-subset S of {0,...,2d-1}, sigma_S maps the positions 0..2d-1 onto the values 1..2d.
-- source:
--   J. Baker, S. Bereg, Z. Miller and I. H. Sudborough, On Formulas and Bounds for Chebyshev Permutation Arrays, arXiv:2612.20285 (2026), Proof of Theorem 5, Construction

import Definitions.hex_40.hex_64.Def_BBMS2026_Defs
import Mathlib

namespace BBMS2026

open Finset

theorem sigmaS_image (d : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range (2 * d))
    (hcard : S.card = d) :
    (Finset.range (2 * d)).image (sigmaS d S) = Finset.Icc 1 (2 * d) := by
  sorry

end BBMS2026

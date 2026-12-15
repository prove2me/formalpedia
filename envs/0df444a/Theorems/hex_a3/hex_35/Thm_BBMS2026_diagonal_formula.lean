-- Prove2me | Theorems.hex_a3.hex_35.Thm_BBMS2026_diagonal_formula
-- name    : BBMS2026.diagonal_formula
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T18:19:26.003475+00:00
-- url     : https://prove2.me/theorems/a3350ff9-0139-516b-80fb-92dc6b0e04fd
-- title:
--   Theorem 5: P(2d,d) = C(2d,d) for every d >= 1
-- statement:
--   For every d >= 1, the largest permutation array on 2d symbols with pairwise Chebyshev distance at least d has exactly C(2d,d) rows.
-- source:
--   J. Baker, S. Bereg, Z. Miller and I. H. Sudborough, On Formulas and Bounds for Chebyshev Permutation Arrays, arXiv:2612.20285 (2026), Theorem 5 (label thm:diagonal)

import Definitions.hex_40.hex_64.Def_BBMS2026_Defs
import Mathlib

namespace BBMS2026

open Finset

theorem diagonal_formula (d : ℕ) (hd : 1 ≤ d) :
    P (2 * d) d = (2 * d).choose d := by
  sorry

end BBMS2026

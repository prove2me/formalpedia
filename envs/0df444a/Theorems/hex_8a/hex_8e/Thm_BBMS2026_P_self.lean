-- Prove2me | Theorems.hex_8a.hex_8e.Thm_BBMS2026_P_self
-- name    : BBMS2026.P_self
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T18:20:25.228058+00:00
-- url     : https://prove2.me/theorems/8a8e1618-cb45-5a98-af49-e4d6ee0ee952
-- title:
--   P(d,d) = 1
-- statement:
--   Two distinct permutations of d symbols are never at Chebyshev distance d, so P(d,d) = 1.
-- source:
--   J. Baker, S. Bereg, Z. Miller and I. H. Sudborough, On Formulas and Bounds for Chebyshev Permutation Arrays, arXiv:2612.20285 (2026), Text after Theorem 1 (used for Corollary 2)

import Definitions.hex_40.hex_64.Def_BBMS2026_Defs
import Mathlib

namespace BBMS2026

open Finset

theorem P_self (d : ℕ) : P d d = 1 := by
  sorry

end BBMS2026

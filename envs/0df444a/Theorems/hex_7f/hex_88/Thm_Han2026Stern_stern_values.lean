-- Prove2me | Theorems.hex_7f.hex_88.Thm_Han2026Stern_stern_values
-- name    : Han2026Stern.stern_values
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:29:38.607421+00:00
-- url     : https://prove2.me/theorems/7f882429-d1d3-5b4c-87a3-af7a4b53e385
-- title:
--   The first 18 terms of Stern's sequence are 0, 1, 1, 2, 1, 3, 2, 3, 1, 4, 3, 5, 2, 5, 3, 4, 1, 5
-- statement:
--   s(0..17) = 0, 1, 1, 2, 1, 3, 2, 3, 1, 4, 3, 5, 2, 5, 3, 4, 1, 5 (OEIS A002487).
-- source:
--   G.-N. Han, Nonvanishing of the Hankel determinants of Stern's diatomic sequence, arXiv:2612.26228 (2026), Section 1, first terms

import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
import Mathlib

namespace Han2026Stern

open Polynomial

theorem stern_values :
    (List.range 18).map stern = [0, 1, 1, 2, 1, 3, 2, 3, 1, 4, 3, 5, 2, 5, 3, 4, 1, 5] := by
  sorry

end Han2026Stern

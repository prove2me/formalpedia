-- Prove2me | Theorems.hex_d4.hex_b7.Thm_Han2026Stern_hankel_table
-- name    : Han2026Stern.hankel_table
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:39:47.763683+00:00
-- url     : https://prove2.me/theorems/d4b7bc62-aabb-5c36-88ef-85d0e6530e40
-- title:
--   Table of Section 1: H_1..H_6 of Stern's sequence are 0, -1, 2, 4, -16, -48
-- statement:
--   The Hankel determinants of orders 1 to 6 of Stern's sequence are 0, -1, 2, 4, -16, -48.
-- source:
--   G.-N. Han, Nonvanishing of the Hankel determinants of Stern's diatomic sequence, arXiv:2612.26228 (2026), Section 1, table of H_n

import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
import Mathlib

namespace Han2026Stern

open Polynomial

theorem hankel_table :
    hankel stern 1 = 0 ∧ hankel stern 2 = -1 ∧ hankel stern 3 = 2 ∧ hankel stern 4 = 4 ∧
      hankel stern 5 = -16 ∧ hankel stern 6 = -48 := by
  sorry

end Han2026Stern

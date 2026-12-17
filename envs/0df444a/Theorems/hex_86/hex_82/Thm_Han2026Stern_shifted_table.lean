-- Prove2me | Theorems.hex_86.hex_82.Thm_Han2026Stern_shifted_table
-- name    : Han2026Stern.shifted_table
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:42:06.580029+00:00
-- url     : https://prove2.me/theorems/8682c7d2-2d49-5ef1-9ef9-efc34020d1db
-- title:
--   Shifted determinants: det(s(i+j+1)) of orders 1..5 are 1, 1, -2, 0, 32
-- statement:
--   For the shifted series G = S/x, the Hankel determinants of orders 1 to 5 are 1, 1, -2, 0, 32; in particular H_4(G) = 0.
-- source:
--   G.-N. Han, Nonvanishing of the Hankel determinants of Stern's diatomic sequence, arXiv:2612.26228 (2026), Section 5.1, table of H_n(G)

import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
import Mathlib

namespace Han2026Stern

open Polynomial

theorem shifted_table :
    hankel (fun n => stern (n + 1)) 1 = 1 ∧ hankel (fun n => stern (n + 1)) 2 = 1 ∧
      hankel (fun n => stern (n + 1)) 3 = -2 ∧ hankel (fun n => stern (n + 1)) 4 = 0 ∧
      hankel (fun n => stern (n + 1)) 5 = 32 := by
  sorry

end Han2026Stern

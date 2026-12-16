-- Prove2me | Theorems.hex_b7.hex_86.Thm_Lu2026OA_dm_small
-- name    : Lu2026OA.dm_small
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:18:44.896591+00:00
-- url     : https://prove2.me/theorems/b7866dd2-9723-5a4a-b604-eebc8c17dcb9
-- title:
--   Theorem 3.1 for v = 15, 21, 33, 39
-- statement:
--   Z_15, Z_21, Z_33 and Z_39 admit four-row difference matrices with adders.
-- source:
--   X.-N. Lu, Orthogonal arrays OA(3,6,v) exist for all odd v >= 5, arXiv:2612.20554 (2026), Theorem 3.1

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib

namespace Lu2026OA

theorem dm_small :
    HasDMAdder (ZMod (3 * 5)) ∧ HasDMAdder (ZMod (3 * 7)) ∧ HasDMAdder (ZMod (3 * 11)) ∧
      HasDMAdder (ZMod (3 * 13)) := by
  sorry

end Lu2026OA

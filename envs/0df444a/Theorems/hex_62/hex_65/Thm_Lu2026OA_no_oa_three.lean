-- Prove2me | Theorems.hex_62.hex_65.Thm_Lu2026OA_no_oa_three
-- name    : Lu2026OA.no_oa_three
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:18:22.738723+00:00
-- url     : https://prove2.me/theorems/6265567b-8da0-50aa-883a-ec20ad2d99a7
-- title:
--   No OA(3, 6, 3)
-- statement:
--   There is no orthogonal array OA(3, 6, 3).
-- source:
--   X.-N. Lu, Orthogonal arrays OA(3,6,v) exist for all odd v >= 5, arXiv:2612.20554 (2026), Section 3, proof of Theorem 1.1

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib

namespace Lu2026OA

theorem no_oa_three : ¬ HasOA 3 6 3 := by
  sorry

end Lu2026OA

-- Prove2me | Theorems.hex_88.hex_42.Thm_Helfgott_a1_numeric_final5
-- name    : Helfgott.a1_numeric_final5
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-14T11:38:59.866901+00:00
-- url     : https://prove2.me/theorems/88428245-53de-556a-bff0-2706e3fa830a
-- title:
--   a1 numeric final
-- statement:
--   a1 numeric via A1Certs4.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_60.hex_79.Def_A1Certs4
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_numeric_final5 {L : ℝ} (hL : 15.6 ≤ L) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott

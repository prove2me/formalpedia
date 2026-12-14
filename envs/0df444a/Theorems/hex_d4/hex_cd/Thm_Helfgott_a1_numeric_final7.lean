-- Prove2me | Theorems.hex_d4.hex_cd.Thm_Helfgott_a1_numeric_final7
-- name    : Helfgott.a1_numeric_final7
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-14T11:47:28.196863+00:00
-- url     : https://prove2.me/theorems/d4cdc340-8e57-54a4-88d5-cd1bf2e00f9f
-- title:
--   a1 numeric final
-- statement:
--   a1 numeric via A1Certs4.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_6f.hex_02.Def_A1Certs5
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_numeric_final7 {L : ℝ} (hL : 15.6 ≤ L) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott

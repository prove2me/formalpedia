-- Prove2me | Theorems.hex_76.hex_cc.Thm_Helfgott_a1_numeric_book
-- name    : Helfgott.a1_numeric_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:14:01.407065+00:00
-- url     : https://prove2.me/theorems/76cc615c-9524-5fe0-abca-54c2f2262d04
-- title:
--   a1 master numerical inequality, to be split into interval pieces.
-- statement:
--   a1 master numerical inequality, to be split into interval pieces.
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG29b/TG30d definition packages.

import Mathlib
import Definitions.hex_2a.hex_6d.Def_TG29b
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_numeric_book {L : ℝ} (hL : 15.6 ≤ L) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott

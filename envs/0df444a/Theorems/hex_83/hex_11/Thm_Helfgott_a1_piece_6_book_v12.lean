-- Prove2me | Theorems.hex_83.hex_11.Thm_Helfgott_a1_piece_6_book_v12
-- name    : Helfgott.a1_piece_6_book_v12
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-14T09:44:50.248962+00:00
-- url     : https://prove2.me/theorems/83113e48-95a6-5d24-9611-d80bc0f92081
-- title:
--   a1_piece_6_book V12
-- statement:
--   a1_piece_6_book clean.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_8f.hex_86.Def_ABCleanBridgeV12
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_piece_6_book_v12 {L : ℝ} (haL : (23 : ℝ) ≤ L) (hLb : L ≤ 25.5) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott

-- Prove2me | Theorems.hex_79.hex_1d.Thm_Helfgott_a1_piece_4_book_v12
-- name    : Helfgott.a1_piece_4_book_v12
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-14T09:43:15.523384+00:00
-- url     : https://prove2.me/theorems/791d1747-0276-5c7a-a5ad-ba5151d57c6c
-- title:
--   a1_piece_4_book V12
-- statement:
--   a1_piece_4_book clean.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_8f.hex_86.Def_ABCleanBridgeV12
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_piece_4_book_v12 {L : ℝ} (haL : (19.5 : ℝ) ≤ L) (hLb : L ≤ 21) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott

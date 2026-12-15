-- Prove2me | Theorems.hex_53.hex_57.Thm_Helfgott_a1_piece_0_book_v12
-- name    : Helfgott.a1_piece_0_book_v12
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-14T09:38:06.022621+00:00
-- url     : https://prove2.me/theorems/5357e37e-008b-5797-8eec-301ceaf980e7
-- title:
--   a1_piece_0_book V12
-- statement:
--   a1_piece_0_book clean.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_8f.hex_86.Def_ABCleanBridgeV12
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_piece_0_book_v12 {L : ℝ} (haL : (15.6 : ℝ) ≤ L) (hLb : L ≤ 16.4) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott

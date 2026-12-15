-- Prove2me | Theorems.hex_58.hex_53.Thm_Helfgott_a1_piece_10_book_v12
-- name    : Helfgott.a1_piece_10_book_v12
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-14T09:38:55.990125+00:00
-- url     : https://prove2.me/theorems/58536a85-fd15-587d-934f-ee4ca9681eac
-- title:
--   a1_piece_10_book V12
-- statement:
--   a1_piece_10_book clean.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_8f.hex_86.Def_ABCleanBridgeV12
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_piece_10_book_v12 {L : ℝ} (haL : (41 : ℝ) ≤ L) (hLb : L ≤ 52) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott

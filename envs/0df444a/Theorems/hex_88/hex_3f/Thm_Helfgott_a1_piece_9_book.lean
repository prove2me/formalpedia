-- Prove2me | Theorems.hex_88.hex_3f.Thm_Helfgott_a1_piece_9_book
-- name    : Helfgott.a1_piece_9_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:15:26.207387+00:00
-- url     : https://prove2.me/theorems/883f412f-96f8-50d9-8993-52fe351c43f2
-- title:
--   a1 numerical certificate piece 9 (34 <= L <= 41).
-- statement:
--   a1 numerical certificate piece 9 (34 <= L <= 41).
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG29b/TG30d definition packages.

import Mathlib
import Definitions.hex_2a.hex_6d.Def_TG29b
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_piece_9_book {L : ℝ} (haL : (34 : ℝ) ≤ L) (hLb : L ≤ 41) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott

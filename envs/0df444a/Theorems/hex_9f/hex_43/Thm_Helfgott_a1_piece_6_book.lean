-- Prove2me | Theorems.hex_9f.hex_43.Thm_Helfgott_a1_piece_6_book
-- name    : Helfgott.a1_piece_6_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:15:23.669313+00:00
-- url     : https://prove2.me/theorems/9f43000f-14b1-5aba-9599-10200156901d
-- title:
--   a1 numerical certificate piece 6 (23 <= L <= 25.5).
-- statement:
--   a1 numerical certificate piece 6 (23 <= L <= 25.5).
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG29b/TG30d definition packages.

import Mathlib
import Definitions.hex_2a.hex_6d.Def_TG29b
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_piece_6_book {L : ℝ} (haL : (23 : ℝ) ≤ L) (hLb : L ≤ 25.5) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott

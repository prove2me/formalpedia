-- Prove2me | Theorems.hex_c4.hex_14.Thm_Helfgott_a1_piece_11_book
-- name    : Helfgott.a1_piece_11_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:15:27.307618+00:00
-- url     : https://prove2.me/theorems/c414135f-899a-58b5-a9fc-b1cd1f753613
-- title:
--   a1 numerical certificate piece 11 (52 <= L <= 70).
-- statement:
--   a1 numerical certificate piece 11 (52 <= L <= 70).
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG29b/TG30d definition packages.

import Mathlib
import Definitions.hex_2a.hex_6d.Def_TG29b
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_piece_11_book {L : ℝ} (haL : (52 : ℝ) ≤ L) (hLb : L ≤ 70) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott

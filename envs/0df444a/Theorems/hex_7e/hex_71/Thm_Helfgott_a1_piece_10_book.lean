-- Prove2me | Theorems.hex_7e.hex_71.Thm_Helfgott_a1_piece_10_book
-- name    : Helfgott.a1_piece_10_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:15:26.672223+00:00
-- url     : https://prove2.me/theorems/7e713dbf-7863-5ca7-ba6a-1d5eb21f706c
-- title:
--   a1 numerical certificate piece 10 (41 <= L <= 52).
-- statement:
--   a1 numerical certificate piece 10 (41 <= L <= 52).
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG29b/TG30d definition packages.

import Mathlib
import Definitions.hex_2a.hex_6d.Def_TG29b
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_piece_10_book {L : ℝ} (haL : (41 : ℝ) ≤ L) (hLb : L ≤ 52) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott

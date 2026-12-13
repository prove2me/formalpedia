-- Prove2me | Theorems.hex_8b.hex_80.Thm_Helfgott_a1_piece_3_book
-- name    : Helfgott.a1_piece_3_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:15:22.072597+00:00
-- url     : https://prove2.me/theorems/8b8087ac-f01c-5bc7-82c3-0edb5c32da69
-- title:
--   a1 numerical certificate piece 3 (18.3 <= L <= 19.5).
-- statement:
--   a1 numerical certificate piece 3 (18.3 <= L <= 19.5).
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG29b/TG30d definition packages.

import Mathlib
import Definitions.hex_2a.hex_6d.Def_TG29b
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_piece_3_book {L : ℝ} (haL : (18.3 : ℝ) ≤ L) (hLb : L ≤ 19.5) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott

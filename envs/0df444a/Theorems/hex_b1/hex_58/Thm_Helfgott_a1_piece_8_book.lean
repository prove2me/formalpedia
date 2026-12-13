-- Prove2me | Theorems.hex_b1.hex_58.Thm_Helfgott_a1_piece_8_book
-- name    : Helfgott.a1_piece_8_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:15:25.27489+00:00
-- url     : https://prove2.me/theorems/b1581b8f-29ba-56a9-8b60-ca4524bf8030
-- title:
--   a1 numerical certificate piece 8 (29 <= L <= 34).
-- statement:
--   a1 numerical certificate piece 8 (29 <= L <= 34).
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG29b/TG30d definition packages.

import Mathlib
import Definitions.hex_2a.hex_6d.Def_TG29b
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_piece_8_book {L : ℝ} (haL : (29 : ℝ) ≤ L) (hLb : L ≤ 34) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott

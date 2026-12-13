-- Prove2me | Theorems.hex_88.hex_fd.Thm_Helfgott_a1_piece_7_book
-- name    : Helfgott.a1_piece_7_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:15:25.044812+00:00
-- url     : https://prove2.me/theorems/88fd1719-6612-5105-9d14-8ed33e279ea9
-- title:
--   a1 numerical certificate piece 7 (25.5 <= L <= 29).
-- statement:
--   a1 numerical certificate piece 7 (25.5 <= L <= 29).
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG29b/TG30d definition packages.

import Mathlib
import Definitions.hex_2a.hex_6d.Def_TG29b
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_piece_7_book {L : ℝ} (haL : (25.5 : ℝ) ≤ L) (hLb : L ≤ 29) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott

-- Prove2me | Theorems.hex_ba.hex_4d.Thm_Helfgott_b_piece_2_book
-- name    : Helfgott.b_piece_2_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:15:30.092348+00:00
-- url     : https://prove2.me/theorems/ba4d6db2-9080-5b67-94d7-fd8216365759
-- title:
--   b numerical certificate piece 2 (18.78 <= L <= 21).
-- statement:
--   b numerical certificate piece 2 (18.78 <= L <= 21).
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG29b/TG30d definition packages.

import Mathlib
import Definitions.hex_56.hex_ba.Def_TG30d
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem b_piece_2_book {L : ℝ} (haL : (18.78 : ℝ) ≤ L) (hLb : L ≤ 21) :
    √(12 * a1F0 L * bX0 L * bB0 L) + bSEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott

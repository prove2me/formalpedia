-- Prove2me | Theorems.hex_b8.hex_e5.Thm_Helfgott_b_piece_0_book
-- name    : Helfgott.b_piece_0_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:15:28.789863+00:00
-- url     : https://prove2.me/theorems/b8e5aae2-c3da-5312-8479-70e00902b57d
-- title:
--   b numerical certificate piece 0 (15.6 <= L <= 17).
-- statement:
--   b numerical certificate piece 0 (15.6 <= L <= 17).
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG29b/TG30d definition packages.

import Mathlib
import Definitions.hex_56.hex_ba.Def_TG30d
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem b_piece_0_book {L : ℝ} (haL : (15.6 : ℝ) ≤ L) (hLb : L ≤ 17) :
    √(12 * a1F0 L * bX0 L * bB0 L) + bSEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott

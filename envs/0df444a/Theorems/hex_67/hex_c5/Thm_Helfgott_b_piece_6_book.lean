-- Prove2me | Theorems.hex_67.hex_c5.Thm_Helfgott_b_piece_6_book
-- name    : Helfgott.b_piece_6_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:15:33.618339+00:00
-- url     : https://prove2.me/theorems/67c5077e-ac2e-5986-88d8-0c978783ee09
-- title:
--   b numerical certificate piece 6 (40 <= L <= 55).
-- statement:
--   b numerical certificate piece 6 (40 <= L <= 55).
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG29b/TG30d definition packages.

import Mathlib
import Definitions.hex_56.hex_ba.Def_TG30d
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem b_piece_6_book {L : ℝ} (haL : (40 : ℝ) ≤ L) (hLb : L ≤ 55) :
    √(12 * a1F0 L * bX0 L * bB0 L) + bSEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott

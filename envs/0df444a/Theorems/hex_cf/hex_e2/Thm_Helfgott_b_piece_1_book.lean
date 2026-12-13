-- Prove2me | Theorems.hex_cf.hex_e2.Thm_Helfgott_b_piece_1_book
-- name    : Helfgott.b_piece_1_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:15:29.43046+00:00
-- url     : https://prove2.me/theorems/cfe246b1-805e-5e0d-8531-65f1f8cf56d0
-- title:
--   b numerical certificate piece 1 (17 <= L <= 18.78).
-- statement:
--   b numerical certificate piece 1 (17 <= L <= 18.78).
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG29b/TG30d definition packages.

import Mathlib
import Definitions.hex_56.hex_ba.Def_TG30d
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem b_piece_1_book {L : ℝ} (haL : (17 : ℝ) ≤ L) (hLb : L ≤ 18.78) :
    √(12 * a1F0 L * bX0 L * bB0 L) + bSEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott

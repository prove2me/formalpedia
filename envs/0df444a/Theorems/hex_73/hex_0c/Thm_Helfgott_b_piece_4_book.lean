-- Prove2me | Theorems.hex_73.hex_0c.Thm_Helfgott_b_piece_4_book
-- name    : Helfgott.b_piece_4_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:15:31.295416+00:00
-- url     : https://prove2.me/theorems/730cafcd-eb80-56df-a3e5-0360856ddfc4
-- title:
--   b numerical certificate piece 4 (25 <= L <= 30).
-- statement:
--   b numerical certificate piece 4 (25 <= L <= 30).
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG29b/TG30d definition packages.

import Mathlib
import Definitions.hex_56.hex_ba.Def_TG30d
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem b_piece_4_book {L : ℝ} (haL : (25 : ℝ) ≤ L) (hLb : L ≤ 30) :
    √(12 * a1F0 L * bX0 L * bB0 L) + bSEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott

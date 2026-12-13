-- Prove2me | Theorems.hex_68.hex_82.Thm_Helfgott_b_piece_asym_book
-- name    : Helfgott.b_piece_asym_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:15:33.513923+00:00
-- url     : https://prove2.me/theorems/688289c2-42ea-5885-a1c7-5a617df3241f
-- title:
--   b numerical certificate asymptotic piece (55 <= L).
-- statement:
--   b numerical certificate asymptotic piece (55 <= L).
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG29b/TG30d definition packages.

import Mathlib
import Definitions.hex_56.hex_ba.Def_TG30d
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem b_piece_asym_book {L : ℝ} (hL : 55 ≤ L) :
    √(12 * a1F0 L * bX0 L * bB0 L) + bSEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott

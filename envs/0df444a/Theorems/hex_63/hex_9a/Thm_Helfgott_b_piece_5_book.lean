-- Prove2me | Theorems.hex_63.hex_9a.Thm_Helfgott_b_piece_5_book
-- name    : Helfgott.b_piece_5_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:15:32.743959+00:00
-- url     : https://prove2.me/theorems/639abe29-cfda-506c-b32a-826697aef868
-- title:
--   b numerical certificate piece 5 (30 <= L <= 40).
-- statement:
--   b numerical certificate piece 5 (30 <= L <= 40).
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG29b/TG30d definition packages.

import Mathlib
import Definitions.hex_56.hex_ba.Def_TG30d
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem b_piece_5_book {L : ℝ} (haL : (30 : ℝ) ≤ L) (hLb : L ≤ 40) :
    √(12 * a1F0 L * bX0 L * bB0 L) + bSEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott

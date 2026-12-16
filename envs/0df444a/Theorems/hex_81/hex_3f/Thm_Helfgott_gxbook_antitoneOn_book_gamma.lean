-- Prove2me | Theorems.hex_81.hex_3f.Thm_Helfgott_gxbook_antitoneOn_book_gamma
-- name    : Helfgott.gxbook_antitoneOn_book_gamma
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T00:24:26.984952+00:00
-- url     : https://prove2.me/theorems/813fbc89-49d7-5c55-80f2-dd0c2c7c15d4
-- title:
--   $g_x(r)$ is non-increasing on $[670,\,x^{1/3}/6]$ (true-gamma clone)
-- statement:
--   True-Euler-constant gamma-safe clone of Helfgott.gxbook_antitoneOn_book. The statement is unchanged modulo the gamma numerical module.
-- source:
--   Automated true-gamma clone of Helfgott.gxbook_antitoneOn_book

import Mathlib
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem gxbook_antitoneOn_book_gamma (z : ℝ) (hz : 2.16e20 ≤ z) :
    AntitoneOn (fun r => gxbook z r) (Set.Icc 670 (z ^ (1 / 3 : ℝ) / 6)) := by sorry

end Helfgott

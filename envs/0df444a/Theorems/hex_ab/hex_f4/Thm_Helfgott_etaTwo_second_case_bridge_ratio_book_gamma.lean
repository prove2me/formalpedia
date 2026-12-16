-- Prove2me | Theorems.hex_ab.hex_f4.Thm_Helfgott_etaTwo_second_case_bridge_ratio_book_gamma
-- name    : Helfgott.etaTwo_second_case_bridge_ratio_book_gamma
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T01:30:08.604589+00:00
-- url     : https://prove2.me/theorems/abf45920-a433-5b4d-a5eb-6d5aa9f46dc4
-- title:
--   [H, Lemma C.2.2] $q/\varphi(q)\le1.948\log\log T+1$ for $q\le T/6$ (true-gamma clone)
-- statement:
--   True-Euler-constant gamma-safe clone of Helfgott.etaTwo_second_case_bridge_ratio_book. The statement is unchanged modulo the gamma numerical module.
-- source:
--   Automated true-gamma clone of Helfgott.etaTwo_second_case_bridge_ratio_book

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_second_case_bridge_ratio_book_gamma (z : ℝ) (q : ℕ)
    (hz : 2.16e20 ≤ z) (hq1 : 1 ≤ q) (hqT : (q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6) :
    (q : ℝ) / (Nat.totient q : ℝ) ≤ 1.948 * Real.log (Real.log (z ^ (1 / 3 : ℝ))) + 1 := by sorry

end Helfgott

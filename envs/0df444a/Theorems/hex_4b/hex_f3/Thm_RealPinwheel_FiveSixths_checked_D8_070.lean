-- Prove2me | Theorems.hex_4b.hex_f3.Thm_RealPinwheel_FiveSixths_checked_D8_070
-- name    : RealPinwheel.FiveSixths.checked_D8_070
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T05:06:50.997625+00:00
-- url     : https://prove2.me/theorems/4bf396f1-8a5a-4352-aaa6-5140f68173eb
-- title:
--   Verified witness block D8_070
-- statement:
--   For every word in the exact witness block D8_070, the integer execution-count recurrence, mean inequality, and prefix/suffix discrepancy bounds all hold. Its positive period length is at most 608.
--
--   $$\forall w\in W_{\mathrm{block}},\quad\operatorname{Checked}(w)\quad\text{and}\quad |w|\le 608.$$
--
--   This is the finite arithmetic part of the source certificate verification. Combined with witness soundness, it validates the annotated density boxes for arbitrary real periods; real-domain coverage remains a separate assertion.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate D8, entries 369–377.

import Definitions.hex_b9.hex_a5.Def_RealPinwheel_FiveSixths_WitnessD8_070
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.checked_D8_070 : ∀ j : Fin 9, witnessCheck (witnessD8_070 j) = true ∧ (witnessD8_070 j).length ≤ 608 := by sorry

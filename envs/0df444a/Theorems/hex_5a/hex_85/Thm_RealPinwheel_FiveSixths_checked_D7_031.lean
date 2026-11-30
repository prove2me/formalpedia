-- Prove2me | Theorems.hex_5a.hex_85.Thm_RealPinwheel_FiveSixths_checked_D7_031
-- name    : RealPinwheel.FiveSixths.checked_D7_031
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T04:42:58.737204+00:00
-- url     : https://prove2.me/theorems/5a852252-13a7-46a6-a22e-f2d4a453c9c8
-- title:
--   Verified witness block D7_031
-- statement:
--   For every word in the exact witness block D7_031, the integer execution-count recurrence, mean inequality, and prefix/suffix discrepancy bounds all hold. Its positive period length is at most 352.
--
--   $$\forall w\in W_{\mathrm{block}},\quad\operatorname{Checked}(w)\quad\text{and}\quad |w|\le 352.$$
--
--   This is the finite arithmetic part of the source certificate verification. Combined with witness soundness, it validates the annotated density boxes for arbitrary real periods; real-domain coverage remains a separate assertion.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate D7, entries 377–395.

import Definitions.hex_38.hex_b5.Def_RealPinwheel_FiveSixths_WitnessD7_031
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.checked_D7_031 : ∀ j : Fin 19, witnessCheck (witnessD7_031 j) = true ∧ (witnessD7_031 j).length ≤ 352 := by sorry

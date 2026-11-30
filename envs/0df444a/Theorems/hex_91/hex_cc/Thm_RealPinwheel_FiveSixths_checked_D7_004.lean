-- Prove2me | Theorems.hex_91.hex_cc.Thm_RealPinwheel_FiveSixths_checked_D7_004
-- name    : RealPinwheel.FiveSixths.checked_D7_004
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T04:16:28.38259+00:00
-- url     : https://prove2.me/theorems/91cca598-8031-4100-925a-198f1dd4c603
-- title:
--   Verified witness block D7_004
-- statement:
--   For every word in the exact witness block D7_004, the integer execution-count recurrence, mean inequality, and prefix/suffix discrepancy bounds all hold. Its positive period length is at most 352.
--
--   $$\forall w\in W_{\mathrm{block}},\quad\operatorname{Checked}(w)\quad\text{and}\quad |w|\le 352.$$
--
--   This is the finite arithmetic part of the source certificate verification. Combined with witness soundness, it validates the annotated density boxes for arbitrary real periods; real-domain coverage remains a separate assertion.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate D7, entries 22–29.

import Definitions.hex_2d.hex_83.Def_RealPinwheel_FiveSixths_WitnessD7_004
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.checked_D7_004 : ∀ j : Fin 8, witnessCheck (witnessD7_004 j) = true ∧ (witnessD7_004 j).length ≤ 352 := by sorry

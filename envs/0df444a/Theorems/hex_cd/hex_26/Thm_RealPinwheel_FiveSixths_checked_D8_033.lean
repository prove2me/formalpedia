-- Prove2me | Theorems.hex_cd.hex_26.Thm_RealPinwheel_FiveSixths_checked_D8_033
-- name    : RealPinwheel.FiveSixths.checked_D8_033
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T04:45:37.523001+00:00
-- url     : https://prove2.me/theorems/cd26a9d4-39c5-4a80-a224-3b7718b7185d
-- title:
--   Verified witness block D8_033
-- statement:
--   For every word in the exact witness block D8_033, the integer execution-count recurrence, mean inequality, and prefix/suffix discrepancy bounds all hold. Its positive period length is at most 608.
--
--   $$\forall w\in W_{\mathrm{block}},\quad\operatorname{Checked}(w)\quad\text{and}\quad |w|\le 608.$$
--
--   This is the finite arithmetic part of the source certificate verification. Combined with witness soundness, it validates the annotated density boxes for arbitrary real periods; real-domain coverage remains a separate assertion.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate D8, entries 113–117.

import Definitions.hex_d4.hex_7a.Def_RealPinwheel_FiveSixths_WitnessD8_033
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.checked_D8_033 : ∀ j : Fin 5, witnessCheck (witnessD8_033 j) = true ∧ (witnessD8_033 j).length ≤ 608 := by sorry

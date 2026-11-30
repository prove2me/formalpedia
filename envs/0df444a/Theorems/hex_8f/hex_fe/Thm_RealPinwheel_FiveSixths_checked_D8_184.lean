-- Prove2me | Theorems.hex_8f.hex_fe.Thm_RealPinwheel_FiveSixths_checked_D8_184
-- name    : RealPinwheel.FiveSixths.checked_D8_184
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T06:34:46.387585+00:00
-- url     : https://prove2.me/theorems/8ffe9c78-dcc2-4ff0-b97f-e7743767afa0
-- title:
--   Verified witness block D8_184
-- statement:
--   For every word in the exact witness block D8_184, the integer execution-count recurrence, mean inequality, and prefix/suffix discrepancy bounds all hold. Its positive period length is at most 608.
--
--   $$\forall w\in W_{\mathrm{block}},\quad\operatorname{Checked}(w)\quad\text{and}\quad |w|\le 608.$$
--
--   This is the finite arithmetic part of the source certificate verification. Combined with witness soundness, it validates the annotated density boxes for arbitrary real periods; real-domain coverage remains a separate assertion.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate D8, entries 1893–1912.

import Definitions.hex_e4.hex_e8.Def_RealPinwheel_FiveSixths_WitnessD8_184
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.checked_D8_184 : ∀ j : Fin 20, witnessCheck (witnessD8_184 j) = true ∧ (witnessD8_184 j).length ≤ 608 := by sorry

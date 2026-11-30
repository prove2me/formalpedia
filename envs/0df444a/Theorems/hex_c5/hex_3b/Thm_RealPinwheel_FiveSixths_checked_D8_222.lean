-- Prove2me | Theorems.hex_c5.hex_3b.Thm_RealPinwheel_FiveSixths_checked_D8_222
-- name    : RealPinwheel.FiveSixths.checked_D8_222
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T07:10:11.441601+00:00
-- url     : https://prove2.me/theorems/c53b8f5d-b546-41cb-9bf9-01454868de03
-- title:
--   Verified witness block D8_222
-- statement:
--   For every word in the exact witness block D8_222, the integer execution-count recurrence, mean inequality, and prefix/suffix discrepancy bounds all hold. Its positive period length is at most 608.
--
--   $$\forall w\in W_{\mathrm{block}},\quad\operatorname{Checked}(w)\quad\text{and}\quad |w|\le 608.$$
--
--   This is the finite arithmetic part of the source certificate verification. Combined with witness soundness, it validates the annotated density boxes for arbitrary real periods; real-domain coverage remains a separate assertion.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate D8, entries 2779–2805.

import Definitions.hex_b2.hex_ea.Def_RealPinwheel_FiveSixths_WitnessD8_222
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.checked_D8_222 : ∀ j : Fin 27, witnessCheck (witnessD8_222 j) = true ∧ (witnessD8_222 j).length ≤ 608 := by sorry

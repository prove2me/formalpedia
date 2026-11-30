-- Prove2me | Theorems.hex_a3.hex_e5.Thm_RealPinwheel_FiveSixths_checked_D6_006
-- name    : RealPinwheel.FiveSixths.checked_D6_006
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T04:28:33.26823+00:00
-- url     : https://prove2.me/theorems/a3e597a9-6b37-4e1a-9cc0-932351eaf525
-- title:
--   Verified witness block D6_006
-- statement:
--   For every word in the exact witness block D6_006, the integer execution-count recurrence, mean inequality, and prefix/suffix discrepancy bounds all hold. Its positive period length is at most 64.
--
--   $$\forall w\in W_{\mathrm{block}},\quad\operatorname{Checked}(w)\quad\text{and}\quad |w|\le 64.$$
--
--   This is the finite arithmetic part of the source certificate verification. Combined with witness soundness, it validates the annotated density boxes for arbitrary real periods; real-domain coverage remains a separate assertion.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate D6, entries 133–161.

import Definitions.hex_9a.hex_92.Def_RealPinwheel_FiveSixths_WitnessD6_006
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.checked_D6_006 : ∀ j : Fin 29, witnessCheck (witnessD6_006 j) = true ∧ (witnessD6_006 j).length ≤ 64 := by sorry

-- Prove2me | Theorems.hex_70.hex_49.Thm_RealPinwheel_FiveSixths_checked_D6_002
-- name    : RealPinwheel.FiveSixths.checked_D6_002
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T04:08:14.037304+00:00
-- url     : https://prove2.me/theorems/70492120-5227-4b89-bffa-f1575e08cdb7
-- title:
--   Verified witness block D6_002
-- statement:
--   For every word in the exact witness block D6_002, the integer execution-count recurrence, mean inequality, and prefix/suffix discrepancy bounds all hold. Its positive period length is at most 64.
--
--   $$\forall w\in W_{\mathrm{block}},\quad\operatorname{Checked}(w)\quad\text{and}\quad |w|\le 64.$$
--
--   This is the finite arithmetic part of the source certificate verification. Combined with witness soundness, it validates the annotated density boxes for arbitrary real periods; real-domain coverage remains a separate assertion.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate D6, entries 36–56.

import Definitions.hex_19.hex_06.Def_RealPinwheel_FiveSixths_WitnessD6_002
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.checked_D6_002 : ∀ j : Fin 21, witnessCheck (witnessD6_002 j) = true ∧ (witnessD6_002 j).length ≤ 64 := by sorry

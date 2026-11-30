-- Prove2me | Theorems.hex_8d.hex_20.Thm_RealPinwheel_FiveSixths_checked_P9_120
-- name    : RealPinwheel.FiveSixths.checked_P9_120
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T07:07:33.657377+00:00
-- url     : https://prove2.me/theorems/8d20c7a6-fd20-43dc-86f1-7fe728802ef7
-- title:
--   Verified witness block P9_120
-- statement:
--   For every word in the exact witness block P9_120, the integer execution-count recurrence, mean inequality, and prefix/suffix discrepancy bounds all hold. Its positive period length is at most 1800.
--
--   $$\forall w\in W_{\mathrm{block}},\quad\operatorname{Checked}(w)\quad\text{and}\quad |w|\le 1800.$$
--
--   This is the finite arithmetic part of the source certificate verification. Combined with witness soundness, it validates the annotated density boxes for arbitrary real periods; real-domain coverage remains a separate assertion.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate P9, entries 747–758.

import Definitions.hex_80.hex_61.Def_RealPinwheel_FiveSixths_WitnessP9_120
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.checked_P9_120 : ∀ j : Fin 12, witnessCheck (witnessP9_120 j) = true ∧ (witnessP9_120 j).length ≤ 1800 := by sorry

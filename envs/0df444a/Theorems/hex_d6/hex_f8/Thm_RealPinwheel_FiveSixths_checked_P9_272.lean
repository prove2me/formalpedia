-- Prove2me | Theorems.hex_d6.hex_f8.Thm_RealPinwheel_FiveSixths_checked_P9_272
-- name    : RealPinwheel.FiveSixths.checked_P9_272
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T09:15:17.689458+00:00
-- url     : https://prove2.me/theorems/d6f88836-b524-4519-9113-cb1695b36fd3
-- title:
--   Verified witness block P9_272
-- statement:
--   For every word in the exact witness block P9_272, the integer execution-count recurrence, mean inequality, and prefix/suffix discrepancy bounds all hold. Its positive period length is at most 1800.
--
--   $$\forall w\in W_{\mathrm{block}},\quad\operatorname{Checked}(w)\quad\text{and}\quad |w|\le 1800.$$
--
--   This is the finite arithmetic part of the source certificate verification. Combined with witness soundness, it validates the annotated density boxes for arbitrary real periods; real-domain coverage remains a separate assertion.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate P9, entries 4195–4232.

import Definitions.hex_88.hex_4b.Def_RealPinwheel_FiveSixths_WitnessP9_272
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.checked_P9_272 : ∀ j : Fin 38, witnessCheck (witnessP9_272 j) = true ∧ (witnessP9_272 j).length ≤ 1800 := by sorry

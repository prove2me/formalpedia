-- Prove2me | Theorems.hex_5f.hex_14.Thm_RealPinwheel_FiveSixths_checked_P9_328
-- name    : RealPinwheel.FiveSixths.checked_P9_328
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T09:51:37.612494+00:00
-- url     : https://prove2.me/theorems/5f146d5e-efef-4146-9cd9-d33bd228f25f
-- title:
--   Verified witness block P9_328
-- statement:
--   For every word in the exact witness block P9_328, the integer execution-count recurrence, mean inequality, and prefix/suffix discrepancy bounds all hold. Its positive period length is at most 1800.
--
--   $$\forall w\in W_{\mathrm{block}},\quad\operatorname{Checked}(w)\quad\text{and}\quad |w|\le 1800.$$
--
--   This is the finite arithmetic part of the source certificate verification. Combined with witness soundness, it validates the annotated density boxes for arbitrary real periods; real-domain coverage remains a separate assertion.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate P9, entries 7164–7246.

import Definitions.hex_05.hex_df.Def_RealPinwheel_FiveSixths_WitnessP9_328
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.checked_P9_328 : ∀ j : Fin 83, witnessCheck (witnessP9_328 j) = true ∧ (witnessP9_328 j).length ≤ 1800 := by sorry

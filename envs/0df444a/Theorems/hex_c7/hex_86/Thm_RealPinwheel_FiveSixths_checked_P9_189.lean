-- Prove2me | Theorems.hex_c7.hex_86.Thm_RealPinwheel_FiveSixths_checked_P9_189
-- name    : RealPinwheel.FiveSixths.checked_P9_189
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T08:08:38.094201+00:00
-- url     : https://prove2.me/theorems/c7865adf-e156-4fc7-9df4-23e0cf4a896e
-- title:
--   Verified witness block P9_189
-- statement:
--   For every word in the exact witness block P9_189, the integer execution-count recurrence, mean inequality, and prefix/suffix discrepancy bounds all hold. Its positive period length is at most 1800.
--
--   $$\forall w\in W_{\mathrm{block}},\quad\operatorname{Checked}(w)\quad\text{and}\quad |w|\le 1800.$$
--
--   This is the finite arithmetic part of the source certificate verification. Combined with witness soundness, it validates the annotated density boxes for arbitrary real periods; real-domain coverage remains a separate assertion.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate P9, entries 1832–1852.

import Definitions.hex_ae.hex_f7.Def_RealPinwheel_FiveSixths_WitnessP9_189
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.checked_P9_189 : ∀ j : Fin 21, witnessCheck (witnessP9_189 j) = true ∧ (witnessP9_189 j).length ≤ 1800 := by sorry

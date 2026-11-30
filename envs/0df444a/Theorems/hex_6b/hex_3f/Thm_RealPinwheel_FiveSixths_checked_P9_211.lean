-- Prove2me | Theorems.hex_6b.hex_3f.Thm_RealPinwheel_FiveSixths_checked_P9_211
-- name    : RealPinwheel.FiveSixths.checked_P9_211
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T08:35:01.111142+00:00
-- url     : https://prove2.me/theorems/6b3f34d9-0878-429b-988e-66eb7726a79b
-- title:
--   Verified witness block P9_211
-- statement:
--   For every word in the exact witness block P9_211, the integer execution-count recurrence, mean inequality, and prefix/suffix discrepancy bounds all hold. Its positive period length is at most 1800.
--
--   $$\forall w\in W_{\mathrm{block}},\quad\operatorname{Checked}(w)\quad\text{and}\quad |w|\le 1800.$$
--
--   This is the finite arithmetic part of the source certificate verification. Combined with witness soundness, it validates the annotated density boxes for arbitrary real periods; real-domain coverage remains a separate assertion.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate P9, entries 2331–2355.

import Definitions.hex_f3.hex_56.Def_RealPinwheel_FiveSixths_WitnessP9_211
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.checked_P9_211 : ∀ j : Fin 25, witnessCheck (witnessP9_211 j) = true ∧ (witnessP9_211 j).length ≤ 1800 := by sorry

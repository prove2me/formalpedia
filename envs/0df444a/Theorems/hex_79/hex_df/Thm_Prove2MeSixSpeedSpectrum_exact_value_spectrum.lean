-- Prove2me | Theorems.hex_79.hex_df.Thm_Prove2MeSixSpeedSpectrum_exact_value_spectrum
-- name    : Prove2MeSixSpeedSpectrum.exact_value_spectrum
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:44:09.477481+00:00
-- url     : https://prove2.me/theorems/79dfd1a7-6d7a-5150-b127-a0f246115710
-- title:
--   All realized values strictly below the threshold
-- statement:
--   The values below one sixth are exactly (P−1)/(6P) for P≥7 congruent to 1 or 5 modulo 6. [Original source](https://arxiv.org/abs/2306.10417) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/six-speed-spectrum/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/six-speed-spectrum/README.md)
-- source:
--   Fan and Sun, Amending the Lonely Runner Spectrum Conjecture, six-speed case and Cordella Conjecture 6.2, https://arxiv.org/abs/2306.10417

import Definitions.hex_79.hex_68.Def_Prove2MeSixSpeedSpectrum

open Prove2MeSixSpeedSpectrum

open scoped BigOperators

theorem Prove2MeSixSpeedSpectrum.exact_value_spectrum (x : ℝ) :
    BelowSpectrum 6 x ↔ (∃ p : ℕ, 7 ≤ p ∧ (p%6=1 ∨ p%6=5) ∧ x=((p : ℝ)-1)/(6*(p : ℝ))) := by sorry

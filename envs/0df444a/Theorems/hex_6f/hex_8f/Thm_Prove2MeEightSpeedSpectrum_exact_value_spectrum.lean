-- Prove2me | Theorems.hex_6f.hex_8f.Thm_Prove2MeEightSpeedSpectrum_exact_value_spectrum
-- name    : Prove2MeEightSpeedSpectrum.exact_value_spectrum
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:26:12.88357+00:00
-- url     : https://prove2.me/theorems/6f8f3deb-1790-54ed-b819-3efa6054001f
-- title:
--   All realized values strictly below the threshold
-- statement:
--   The values below one eighth are exactly s/(8s+1) for positive integer s. [Original source](https://arxiv.org/abs/1912.06034) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/eight-speed-spectrum/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/eight-speed-spectrum/README.md)
-- source:
--   Kravitz, The Lonely Runner Spectrum, Conjecture 1.2, eight moving speeds, https://arxiv.org/abs/1912.06034

import Definitions.hex_fb.hex_69.Def_Prove2MeEightSpeedSpectrum

open Prove2MeEightSpeedSpectrum

open scoped BigOperators

theorem Prove2MeEightSpeedSpectrum.exact_value_spectrum (x : ℝ) :
    BelowSpectrum 8 x ↔ (∃ s : ℕ, 0 < s ∧ x=(s : ℝ)/(8*(s : ℝ)+1)) := by sorry

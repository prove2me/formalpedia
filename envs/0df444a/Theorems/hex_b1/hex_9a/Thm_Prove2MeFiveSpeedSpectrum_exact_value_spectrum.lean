-- Prove2me | Theorems.hex_b1.hex_9a.Thm_Prove2MeFiveSpeedSpectrum_exact_value_spectrum
-- name    : Prove2MeFiveSpeedSpectrum.exact_value_spectrum
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:38:01.897131+00:00
-- url     : https://prove2.me/theorems/b19ac6dd-b977-561a-b9ea-a3e1e395644e
-- title:
--   All realized values strictly below the threshold
-- statement:
--   The values below one fifth are exactly s/(5s+1) for positive integer s. [Original source](https://arxiv.org/abs/1912.06034) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/five-speed-spectrum/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/five-speed-spectrum/README.md)
-- source:
--   Kravitz, The Lonely Runner Spectrum, Conjecture 1.2, five moving speeds, https://arxiv.org/abs/1912.06034

import Definitions.hex_94.hex_84.Def_Prove2MeFiveSpeedSpectrum

open Prove2MeFiveSpeedSpectrum

open scoped BigOperators

theorem Prove2MeFiveSpeedSpectrum.exact_value_spectrum (x : ℝ) :
    BelowSpectrum 5 x ↔ (∃ s : ℕ, 0 < s ∧ x=(s : ℝ)/(5*(s : ℝ)+1)) := by sorry

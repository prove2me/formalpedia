-- Prove2me | Theorems.hex_56.hex_83.Thm_Prove2MeSevenSpeedSpectrum_exact_value_spectrum
-- name    : Prove2MeSevenSpeedSpectrum.exact_value_spectrum
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:43:04.417328+00:00
-- url     : https://prove2.me/theorems/56837393-25da-5de5-9b0c-719cad06c07b
-- title:
--   All realized values strictly below the threshold
-- statement:
--   The values below one seventh are s/(7s+1) for positive integers s, together with 3/23, 5/37 and 9/65. [Original source](https://arxiv.org/abs/2306.10417) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/seven-speed-spectrum/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/seven-speed-spectrum/README.md)
-- source:
--   Fan and Sun, Amending the Lonely Runner Spectrum Conjecture, seven-speed case, https://arxiv.org/abs/2306.10417

import Definitions.hex_49.hex_a4.Def_Prove2MeSevenSpeedSpectrum

open Prove2MeSevenSpeedSpectrum

open scoped BigOperators

theorem Prove2MeSevenSpeedSpectrum.exact_value_spectrum (x : ℝ) :
    BelowSpectrum 7 x ↔ (∃ s : ℕ, 0 < s ∧ x=(s : ℝ)/(7*(s : ℝ)+1)) ∨ x=3/23 ∨ x=5/37 ∨ x=9/65 := by sorry

-- Prove2me | Theorems.hex_98.hex_28.Thm_ZetaKernel_height_six_remaining_right_strips
-- name    : ZetaKernel.height_six_remaining_right_strips
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T01:20:17.456851+00:00
-- url     : https://prove2.me/theorems/9828eb81-d557-5cf5-87ed-76ffac4fba28
-- title:
--   Zeta nonvanishing in the two remaining right half-strips between heights two and six
-- statement:
--   For a complex number with real part at least one-half and below one, and absolute imaginary part above two and at most six, the Riemann zeta function is nonzero in the two remaining strips: real part below nine-sixteenths or above fifteen-sixteenths. The omitted middle rectangle is covered by the quarter-shift Gaussian estimate. Reflection in the functional equation handles the left half of the critical strip.
-- source:
--   Remaining subregions of the height-six base case in Terence Tao, Every odd number greater than 1 is the sum of at most five primes, https://arxiv.org/abs/1201.6656v4 , Section 7. Middle-rectangle certificate https://prove2.me/theorems/05be6371-9c64-5066-b6b8-a6afac351643 .

import Mathlib.NumberTheory.LSeries.RiemannZeta

theorem ZetaKernel.height_six_remaining_right_strips (s : ℂ)
    (hhalf : (1 / 2 : ℝ) ≤ s.re) (h1 : s.re < 1)
    (hlo : 2 < |s.im|) (hhi : |s.im| ≤ 6)
    (houtside : s.re < (9 / 16 : ℝ) ∨ (15 / 16 : ℝ) < s.re) :
    riemannZeta s ≠ 0 := by sorry

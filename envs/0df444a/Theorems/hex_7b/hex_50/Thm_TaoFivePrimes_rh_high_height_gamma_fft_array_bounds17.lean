-- Prove2me | Theorems.hex_7b.hex_50.Thm_TaoFivePrimes_rh_high_height_gamma_fft_array_bounds17
-- name    : TaoFivePrimes.rh_high_height_gamma_fft_array_bounds17
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T08:47:18.1551+00:00
-- url     : https://prove2.me/theorems/7b5051f4-08d4-4065-9340-23db8582e343
-- title:
--   TaoFivePrimes.rh_high_height_gamma_fft_array_bounds17
-- statement:
--   Exact shape and magnitude bounds for the two proposed gamma-FFT input matrices at order17:16384 entries,512-entry rows and every biased natural input at most2^167. Checked separately to fit the server verification limit. No analytic, sign, count or RH assertion.
-- source:
--   Existing Platt Fourier construction and Bluestein convolution, DOI10.1090/mcom/3198. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_5d.hex_1f.Def_TaoFivePrimes_RHHighFFTInputR17
import Definitions.hex_a4.hex_2f.Def_TaoFivePrimes_RHHighFFTInputI17

theorem TaoFivePrimes.rh_high_height_gamma_fft_array_bounds17 :
  ∀ rows∈[RHHighFFTInputR17.rows,RHHighFFTInputI17.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by sorry

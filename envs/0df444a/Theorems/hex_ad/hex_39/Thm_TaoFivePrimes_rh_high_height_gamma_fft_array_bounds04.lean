-- Prove2me | Theorems.hex_ad.hex_39.Thm_TaoFivePrimes_rh_high_height_gamma_fft_array_bounds04
-- name    : TaoFivePrimes.rh_high_height_gamma_fft_array_bounds04
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T07:40:48.28198+00:00
-- url     : https://prove2.me/theorems/ad39234b-d9b8-4c4e-a468-6333f9bef31d
-- title:
--   TaoFivePrimes.rh_high_height_gamma_fft_array_bounds04
-- statement:
--   Exact shape and magnitude bounds for the two proposed gamma-FFT input matrices at order4:16384 entries,512-entry rows and every biased natural input at most2^167. Checked separately to fit the server verification limit. No analytic, sign, count or RH assertion.
-- source:
--   Existing Platt Fourier construction and Bluestein convolution, DOI10.1090/mcom/3198. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_7f.hex_72.Def_TaoFivePrimes_RHHighFFTInputR04
import Definitions.hex_ef.hex_61.Def_TaoFivePrimes_RHHighFFTInputI04

theorem TaoFivePrimes.rh_high_height_gamma_fft_array_bounds04 :
  ∀ rows∈[RHHighFFTInputR04.rows,RHHighFFTInputI04.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by sorry

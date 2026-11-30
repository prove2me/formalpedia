-- Prove2me | Theorems.hex_58.hex_39.Thm_TaoFivePrimes_rh_high_height_gamma_fft_array_bounds22
-- name    : TaoFivePrimes.rh_high_height_gamma_fft_array_bounds22
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T09:06:29.325021+00:00
-- url     : https://prove2.me/theorems/5839bc03-1bec-4089-8bb6-ded2a40195e6
-- title:
--   TaoFivePrimes.rh_high_height_gamma_fft_array_bounds22
-- statement:
--   Exact shape and magnitude bounds for the two proposed gamma-FFT input matrices at order22:16384 entries,512-entry rows and every biased natural input at most2^167. Checked separately to fit the server verification limit. No analytic, sign, count or RH assertion.
-- source:
--   Existing Platt Fourier construction and Bluestein convolution, DOI10.1090/mcom/3198. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_76.hex_cb.Def_TaoFivePrimes_RHHighFFTInputR22
import Definitions.hex_8f.hex_dd.Def_TaoFivePrimes_RHHighFFTInputI22

theorem TaoFivePrimes.rh_high_height_gamma_fft_array_bounds22 :
  ∀ rows∈[RHHighFFTInputR22.rows,RHHighFFTInputI22.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by sorry

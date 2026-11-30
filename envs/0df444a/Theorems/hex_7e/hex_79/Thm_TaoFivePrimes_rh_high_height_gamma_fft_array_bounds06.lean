-- Prove2me | Theorems.hex_7e.hex_79.Thm_TaoFivePrimes_rh_high_height_gamma_fft_array_bounds06
-- name    : TaoFivePrimes.rh_high_height_gamma_fft_array_bounds06
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T08:02:33.176978+00:00
-- url     : https://prove2.me/theorems/7e794471-8c9e-40ff-ac0f-ea8b021f5035
-- title:
--   TaoFivePrimes.rh_high_height_gamma_fft_array_bounds06
-- statement:
--   Exact shape and magnitude bounds for the two proposed gamma-FFT input matrices at order6:16384 entries,512-entry rows and every biased natural input at most2^167. Checked separately to fit the server verification limit. No analytic, sign, count or RH assertion.
-- source:
--   Existing Platt Fourier construction and Bluestein convolution, DOI10.1090/mcom/3198. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_b2.hex_f1.Def_TaoFivePrimes_RHHighFFTInputR06
import Definitions.hex_20.hex_c8.Def_TaoFivePrimes_RHHighFFTInputI06

theorem TaoFivePrimes.rh_high_height_gamma_fft_array_bounds06 :
  ∀ rows∈[RHHighFFTInputR06.rows,RHHighFFTInputI06.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by sorry

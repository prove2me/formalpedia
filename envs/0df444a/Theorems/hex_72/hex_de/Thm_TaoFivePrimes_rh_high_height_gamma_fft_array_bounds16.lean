-- Prove2me | Theorems.hex_72.hex_de.Thm_TaoFivePrimes_rh_high_height_gamma_fft_array_bounds16
-- name    : TaoFivePrimes.rh_high_height_gamma_fft_array_bounds16
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T08:37:12.328617+00:00
-- url     : https://prove2.me/theorems/72de1a4c-3262-4b81-b626-80156423204a
-- title:
--   TaoFivePrimes.rh_high_height_gamma_fft_array_bounds16
-- statement:
--   Exact shape and magnitude bounds for the two proposed gamma-FFT input matrices at order16:16384 entries,512-entry rows and every biased natural input at most2^167. Checked separately to fit the server verification limit. No analytic, sign, count or RH assertion.
-- source:
--   Existing Platt Fourier construction and Bluestein convolution, DOI10.1090/mcom/3198. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_9a.hex_17.Def_TaoFivePrimes_RHHighFFTInputR16
import Definitions.hex_05.hex_88.Def_TaoFivePrimes_RHHighFFTInputI16

theorem TaoFivePrimes.rh_high_height_gamma_fft_array_bounds16 :
  ∀ rows∈[RHHighFFTInputR16.rows,RHHighFFTInputI16.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by sorry

-- Prove2me | Theorems.hex_c2.hex_8a.Thm_TaoFivePrimes_rh_high_height_gamma_fft_array_bounds19
-- name    : TaoFivePrimes.rh_high_height_gamma_fft_array_bounds19
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T08:53:20.641553+00:00
-- url     : https://prove2.me/theorems/c28ada7b-5f6e-4641-8969-c63e595948dc
-- title:
--   TaoFivePrimes.rh_high_height_gamma_fft_array_bounds19
-- statement:
--   Exact shape and magnitude bounds for the two proposed gamma-FFT input matrices at order19:16384 entries,512-entry rows and every biased natural input at most2^167. Checked separately to fit the server verification limit. No analytic, sign, count or RH assertion.
-- source:
--   Existing Platt Fourier construction and Bluestein convolution, DOI10.1090/mcom/3198. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_fa.hex_0b.Def_TaoFivePrimes_RHHighFFTInputR19
import Definitions.hex_18.hex_83.Def_TaoFivePrimes_RHHighFFTInputI19

theorem TaoFivePrimes.rh_high_height_gamma_fft_array_bounds19 :
  ∀ rows∈[RHHighFFTInputR19.rows,RHHighFFTInputI19.rows],rows.flatten.length=16384 ∧ rows.all (fun row=>decide (row.length=512) && row.all (fun x=>decide (x≤2^167)))=true := by sorry

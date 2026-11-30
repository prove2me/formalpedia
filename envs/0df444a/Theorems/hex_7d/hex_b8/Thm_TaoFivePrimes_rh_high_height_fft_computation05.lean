-- Prove2me | Theorems.hex_7d.hex_b8.Thm_TaoFivePrimes_rh_high_height_fft_computation05
-- name    : TaoFivePrimes.rh_high_height_fft_computation05
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T03:07:36.260198+00:00
-- url     : https://prove2.me/theorems/7db83420-3fc4-444d-ab92-d7c2c8b70226
-- title:
--   TaoFivePrimes.rh_high_height_fft_computation05
-- statement:
--   Exact integer verification of the first2048 Fourier outputs for the normalized gamma moment order5. Three packed natural-number convolution checks, independently checked input sums, offset removal and80-bit rounding. This arithmetic theorem requires a separate generic DFT soundness and analytic-error proof before it can imply signs or a zero count.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_5f.hex_bc.Def_TaoFivePrimes_RHHighFFTInputR05
import Definitions.hex_1c.hex_f4.Def_TaoFivePrimes_RHHighFFTInputI05
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_65.hex_d3.Def_TaoFivePrimes_RHHighFFTPositive05
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_high_height_fft_computation05 :
  RHHighPackedFFT.output RHHighFFTInputR05.rows.flatten RHHighFFTInputI05.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHHighFFTPositive05.rows.flatten := by sorry

-- Prove2me | Theorems.hex_6a.hex_b8.Thm_TaoFivePrimes_rh_batch01_height_fft_computation02
-- name    : TaoFivePrimes.rh_batch01_height_fft_computation02
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T22:53:55.484305+00:00
-- url     : https://prove2.me/theorems/6ab87ea9-2cfe-4520-860a-e77c1b1f439d
-- title:
--   TaoFivePrimes.rh_batch01_height_fft_computation02
-- statement:
--   Exact integer verification of the first2048 Fourier outputs for the normalized gamma moment order2. Three packed natural-number convolution checks, independently checked input sums, offset removal and80-bit rounding. This arithmetic theorem requires a separate generic DFT soundness and analytic-error proof before it can imply signs or a zero count.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_43.hex_62.Def_TaoFivePrimes_RHBatch01FFTInputR02
import Definitions.hex_9e.hex_da.Def_TaoFivePrimes_RHBatch01FFTInputI02
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_b3.hex_81.Def_TaoFivePrimes_RHBatch01FFTPositive02
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_batch01_height_fft_computation02 :
  RHHighPackedFFT.output RHBatch01FFTInputR02.rows.flatten RHBatch01FFTInputI02.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHBatch01FFTPositive02.rows.flatten := by sorry

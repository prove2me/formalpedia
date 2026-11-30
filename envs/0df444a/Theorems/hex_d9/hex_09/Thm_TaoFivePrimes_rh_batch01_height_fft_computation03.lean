-- Prove2me | Theorems.hex_d9.hex_09.Thm_TaoFivePrimes_rh_batch01_height_fft_computation03
-- name    : TaoFivePrimes.rh_batch01_height_fft_computation03
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T23:30:04.466991+00:00
-- url     : https://prove2.me/theorems/d9093cfe-d198-4d6b-a4f3-7eb0f95745e6
-- title:
--   TaoFivePrimes.rh_batch01_height_fft_computation03
-- statement:
--   Exact integer verification of the first2048 Fourier outputs for the normalized gamma moment order3. Three packed natural-number convolution checks, independently checked input sums, offset removal and80-bit rounding. This arithmetic theorem requires a separate generic DFT soundness and analytic-error proof before it can imply signs or a zero count.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_b5.hex_6c.Def_TaoFivePrimes_RHBatch01FFTInputR03
import Definitions.hex_52.hex_00.Def_TaoFivePrimes_RHBatch01FFTInputI03
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_b5.hex_1f.Def_TaoFivePrimes_RHBatch01FFTPositive03
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_batch01_height_fft_computation03 :
  RHHighPackedFFT.output RHBatch01FFTInputR03.rows.flatten RHBatch01FFTInputI03.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHBatch01FFTPositive03.rows.flatten := by sorry

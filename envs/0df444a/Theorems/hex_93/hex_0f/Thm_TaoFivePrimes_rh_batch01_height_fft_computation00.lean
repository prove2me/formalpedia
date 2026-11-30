-- Prove2me | Theorems.hex_93.hex_0f.Thm_TaoFivePrimes_rh_batch01_height_fft_computation00
-- name    : TaoFivePrimes.rh_batch01_height_fft_computation00
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T20:40:09.72099+00:00
-- url     : https://prove2.me/theorems/930f24a4-9886-4488-aedb-89794aed5943
-- title:
--   TaoFivePrimes.rh_batch01_height_fft_computation00
-- statement:
--   Exact integer verification of the first2048 Fourier outputs for the zeroth normalized gamma moment. Three packed natural-number convolution checks, independently checked input sums, offset removal and80-bit rounding. This arithmetic theorem requires a separate generic DFT soundness and analytic-error proof before it can imply signs or a zero count.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_47.hex_d0.Def_TaoFivePrimes_RHBatch01FFTInputR00
import Definitions.hex_01.hex_97.Def_TaoFivePrimes_RHBatch01FFTInputI00
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_c9.hex_f3.Def_TaoFivePrimes_RHBatch01FFTPositive00
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_batch01_height_fft_computation00 :
  RHHighPackedFFT.output RHBatch01FFTInputR00.rows.flatten RHBatch01FFTInputI00.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHBatch01FFTPositive00.rows.flatten := by sorry

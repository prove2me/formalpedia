-- Prove2me | Theorems.hex_c3.hex_a7.Thm_TaoFivePrimes_rh_high_height_fft_computation24
-- name    : TaoFivePrimes.rh_high_height_fft_computation24
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T05:59:34.869195+00:00
-- url     : https://prove2.me/theorems/c3a7ca0c-05e6-4057-a928-339c521670f1
-- title:
--   TaoFivePrimes.rh_high_height_fft_computation24
-- statement:
--   Exact integer verification of the first2048 Fourier outputs for the normalized gamma moment order24. Three packed natural-number convolution checks, independently checked input sums, offset removal and80-bit rounding. This arithmetic theorem requires a separate generic DFT soundness and analytic-error proof before it can imply signs or a zero count.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_43.hex_ee.Def_TaoFivePrimes_RHHighFFTInputR24
import Definitions.hex_bf.hex_89.Def_TaoFivePrimes_RHHighFFTInputI24
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_70.hex_0b.Def_TaoFivePrimes_RHHighFFTPositive24
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_high_height_fft_computation24 :
  RHHighPackedFFT.output RHHighFFTInputR24.rows.flatten RHHighFFTInputI24.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHHighFFTPositive24.rows.flatten := by sorry

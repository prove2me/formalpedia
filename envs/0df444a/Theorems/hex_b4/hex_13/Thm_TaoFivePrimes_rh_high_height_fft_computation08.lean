-- Prove2me | Theorems.hex_b4.hex_13.Thm_TaoFivePrimes_rh_high_height_fft_computation08
-- name    : TaoFivePrimes.rh_high_height_fft_computation08
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T03:23:44.048427+00:00
-- url     : https://prove2.me/theorems/b413c2f8-537c-402f-9aa4-560b7d0fa06b
-- title:
--   TaoFivePrimes.rh_high_height_fft_computation08
-- statement:
--   Exact integer verification of the first2048 Fourier outputs for the normalized gamma moment order8. Three packed natural-number convolution checks, independently checked input sums, offset removal and80-bit rounding. This arithmetic theorem requires a separate generic DFT soundness and analytic-error proof before it can imply signs or a zero count.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_8d.hex_03.Def_TaoFivePrimes_RHHighFFTInputR08
import Definitions.hex_01.hex_84.Def_TaoFivePrimes_RHHighFFTInputI08
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_0a.hex_81.Def_TaoFivePrimes_RHHighFFTPositive08
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_high_height_fft_computation08 :
  RHHighPackedFFT.output RHHighFFTInputR08.rows.flatten RHHighFFTInputI08.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHHighFFTPositive08.rows.flatten := by sorry

-- Prove2me | Theorems.hex_82.hex_58.Thm_TaoFivePrimes_rh_high_height_fft_computation16
-- name    : TaoFivePrimes.rh_high_height_fft_computation16
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T04:22:25.011492+00:00
-- url     : https://prove2.me/theorems/82582e00-356b-49a5-b266-5588f1e5238e
-- title:
--   TaoFivePrimes.rh_high_height_fft_computation16
-- statement:
--   Exact integer verification of the first2048 Fourier outputs for the normalized gamma moment order16. Three packed natural-number convolution checks, independently checked input sums, offset removal and80-bit rounding. This arithmetic theorem requires a separate generic DFT soundness and analytic-error proof before it can imply signs or a zero count.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_9a.hex_17.Def_TaoFivePrimes_RHHighFFTInputR16
import Definitions.hex_05.hex_88.Def_TaoFivePrimes_RHHighFFTInputI16
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_f0.hex_29.Def_TaoFivePrimes_RHHighFFTPositive16
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_high_height_fft_computation16 :
  RHHighPackedFFT.output RHHighFFTInputR16.rows.flatten RHHighFFTInputI16.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHHighFFTPositive16.rows.flatten := by sorry

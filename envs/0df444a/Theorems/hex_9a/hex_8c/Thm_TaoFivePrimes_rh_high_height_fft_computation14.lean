-- Prove2me | Theorems.hex_9a.hex_8c.Thm_TaoFivePrimes_rh_high_height_fft_computation14
-- name    : TaoFivePrimes.rh_high_height_fft_computation14
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T04:07:15.445986+00:00
-- url     : https://prove2.me/theorems/9a8ce1f8-73b8-4636-a3d0-e6199664e5d2
-- title:
--   TaoFivePrimes.rh_high_height_fft_computation14
-- statement:
--   Exact integer verification of the first2048 Fourier outputs for the normalized gamma moment order14. Three packed natural-number convolution checks, independently checked input sums, offset removal and80-bit rounding. This arithmetic theorem requires a separate generic DFT soundness and analytic-error proof before it can imply signs or a zero count.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_18.hex_d3.Def_TaoFivePrimes_RHHighFFTInputR14
import Definitions.hex_b7.hex_66.Def_TaoFivePrimes_RHHighFFTInputI14
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_44.hex_46.Def_TaoFivePrimes_RHHighFFTPositive14
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_high_height_fft_computation14 :
  RHHighPackedFFT.output RHHighFFTInputR14.rows.flatten RHHighFFTInputI14.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHHighFFTPositive14.rows.flatten := by sorry

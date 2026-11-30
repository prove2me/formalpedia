-- Prove2me | Theorems.hex_c3.hex_37.Thm_TaoFivePrimes_rh_high_height_fft_computation04
-- name    : TaoFivePrimes.rh_high_height_fft_computation04
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T02:58:52.212511+00:00
-- url     : https://prove2.me/theorems/c337ad49-f88f-4537-8ee5-b794411c5dfd
-- title:
--   TaoFivePrimes.rh_high_height_fft_computation04
-- statement:
--   Exact integer verification of the first2048 Fourier outputs for the normalized gamma moment order4. Three packed natural-number convolution checks, independently checked input sums, offset removal and80-bit rounding. This arithmetic theorem requires a separate generic DFT soundness and analytic-error proof before it can imply signs or a zero count.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_7f.hex_72.Def_TaoFivePrimes_RHHighFFTInputR04
import Definitions.hex_ef.hex_61.Def_TaoFivePrimes_RHHighFFTInputI04
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_85.hex_fa.Def_TaoFivePrimes_RHHighFFTPositive04
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_high_height_fft_computation04 :
  RHHighPackedFFT.output RHHighFFTInputR04.rows.flatten RHHighFFTInputI04.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHHighFFTPositive04.rows.flatten := by sorry

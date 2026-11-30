-- Prove2me | Theorems.hex_8a.hex_c3.Thm_TaoFivePrimes_rh_high_height_fft_computation19
-- name    : TaoFivePrimes.rh_high_height_fft_computation19
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T05:10:46.736462+00:00
-- url     : https://prove2.me/theorems/8ac35b1f-0e5c-4b39-9796-a74c7119caf3
-- title:
--   TaoFivePrimes.rh_high_height_fft_computation19
-- statement:
--   Exact integer verification of the first2048 Fourier outputs for the normalized gamma moment order19. Three packed natural-number convolution checks, independently checked input sums, offset removal and80-bit rounding. This arithmetic theorem requires a separate generic DFT soundness and analytic-error proof before it can imply signs or a zero count.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_fa.hex_0b.Def_TaoFivePrimes_RHHighFFTInputR19
import Definitions.hex_18.hex_83.Def_TaoFivePrimes_RHHighFFTInputI19
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_5b.hex_d9.Def_TaoFivePrimes_RHHighFFTPositive19
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_high_height_fft_computation19 :
  RHHighPackedFFT.output RHHighFFTInputR19.rows.flatten RHHighFFTInputI19.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHHighFFTPositive19.rows.flatten := by sorry

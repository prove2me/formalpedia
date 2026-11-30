-- Prove2me | Theorems.hex_5c.hex_25.Thm_TaoFivePrimes_rh_high_height_fft_computation03
-- name    : TaoFivePrimes.rh_high_height_fft_computation03
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T02:56:00.837179+00:00
-- url     : https://prove2.me/theorems/5c252075-6b6b-4d41-bf1a-59dfa198c042
-- title:
--   TaoFivePrimes.rh_high_height_fft_computation03
-- statement:
--   Exact integer verification of the first2048 Fourier outputs for the normalized gamma moment order3. Three packed natural-number convolution checks, independently checked input sums, offset removal and80-bit rounding. This arithmetic theorem requires a separate generic DFT soundness and analytic-error proof before it can imply signs or a zero count.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_92.hex_db.Def_TaoFivePrimes_RHHighFFTInputR03
import Definitions.hex_4f.hex_02.Def_TaoFivePrimes_RHHighFFTInputI03
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_2a.hex_c6.Def_TaoFivePrimes_RHHighFFTPositive03
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_high_height_fft_computation03 :
  RHHighPackedFFT.output RHHighFFTInputR03.rows.flatten RHHighFFTInputI03.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHHighFFTPositive03.rows.flatten := by sorry

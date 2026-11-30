-- Prove2me | Theorems.hex_6c.hex_7b.Thm_TaoFivePrimes_rh_batch01_height_fft_computation04
-- name    : TaoFivePrimes.rh_batch01_height_fft_computation04
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T23:54:45.224287+00:00
-- url     : https://prove2.me/theorems/6c7beab2-1ef7-4b34-9681-31cac662fb05
-- title:
--   TaoFivePrimes.rh_batch01_height_fft_computation04
-- statement:
--   Exact integer verification of the first2048 Fourier outputs for the normalized gamma moment order4. Three packed natural-number convolution checks, independently checked input sums, offset removal and80-bit rounding. This arithmetic theorem requires a separate generic DFT soundness and analytic-error proof before it can imply signs or a zero count.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_fb.hex_0d.Def_TaoFivePrimes_RHBatch01FFTInputR04
import Definitions.hex_dc.hex_7a.Def_TaoFivePrimes_RHBatch01FFTInputI04
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_c9.hex_e8.Def_TaoFivePrimes_RHBatch01FFTPositive04
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_batch01_height_fft_computation04 :
  RHHighPackedFFT.output RHBatch01FFTInputR04.rows.flatten RHBatch01FFTInputI04.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHBatch01FFTPositive04.rows.flatten := by sorry

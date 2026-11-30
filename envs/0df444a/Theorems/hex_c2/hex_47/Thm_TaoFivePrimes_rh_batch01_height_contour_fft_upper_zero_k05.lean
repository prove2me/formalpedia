-- Prove2me | Theorems.hex_c2.hex_47.Thm_TaoFivePrimes_rh_batch01_height_contour_fft_upper_zero_k05
-- name    : TaoFivePrimes.rh_batch01_height_contour_fft_upper_zero_k05
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T09:05:48.929916+00:00
-- url     : https://prove2.me/theorems/c2479b47-5b2c-473c-a29e-4eefd73aef0c
-- title:
--   TaoFivePrimes.rh_batch01_height_contour_fft_upper_zero_k05
-- statement:
--   Exact integer evaluation of the first2048 DFT outputs proposed for the explicit Fourier polynomial on the upper rectangle edge starting atx=0. Three packed convolutions, offset removal and80-bit rounding are checked in Lean. Separate spectrum-accuracy and analytic DFT-soundness proofs are required before any contour or zero-count conclusion.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_32.hex_98.Def_TaoFivePrimes_RHBatch01ContourInputRUpperZeroK05
import Definitions.hex_71.hex_85.Def_TaoFivePrimes_RHBatch01ContourInputIUpperZeroK05
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_57.hex_d1.Def_TaoFivePrimes_RHBatch01ContourOutputUpperZeroK05
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_batch01_height_contour_fft_upper_zero_k05 :
  RHHighPackedFFT.output RHBatch01ContourInputRUpperZeroK05.rows.flatten RHBatch01ContourInputIUpperZeroK05.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHBatch01ContourOutputUpperZeroK05.rows.flatten := by sorry

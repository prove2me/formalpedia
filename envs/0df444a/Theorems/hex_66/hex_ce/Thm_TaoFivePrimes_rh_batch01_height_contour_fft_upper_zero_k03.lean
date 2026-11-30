-- Prove2me | Theorems.hex_66.hex_ce.Thm_TaoFivePrimes_rh_batch01_height_contour_fft_upper_zero_k03
-- name    : TaoFivePrimes.rh_batch01_height_contour_fft_upper_zero_k03
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T23:09:21.021323+00:00
-- url     : https://prove2.me/theorems/66ce325b-9281-4168-a060-ede85901151f
-- title:
--   TaoFivePrimes.rh_batch01_height_contour_fft_upper_zero_k03
-- statement:
--   Exact integer evaluation of the first2048 DFT outputs proposed for the explicit Fourier polynomial on the upper rectangle edge starting atx=0. Three packed convolutions, offset removal and80-bit rounding are checked in Lean. Separate spectrum-accuracy and analytic DFT-soundness proofs are required before any contour or zero-count conclusion.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_a2.hex_9b.Def_TaoFivePrimes_RHBatch01ContourInputRUpperZeroK03
import Definitions.hex_51.hex_e1.Def_TaoFivePrimes_RHBatch01ContourInputIUpperZeroK03
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_32.hex_58.Def_TaoFivePrimes_RHBatch01ContourOutputUpperZeroK03
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_batch01_height_contour_fft_upper_zero_k03 :
  RHHighPackedFFT.output RHBatch01ContourInputRUpperZeroK03.rows.flatten RHBatch01ContourInputIUpperZeroK03.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHBatch01ContourOutputUpperZeroK03.rows.flatten := by sorry

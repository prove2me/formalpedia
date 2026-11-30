-- Prove2me | Theorems.hex_da.hex_8f.Thm_TaoFivePrimes_rh_batch01_height_contour_fft_upper_zero_k07
-- name    : TaoFivePrimes.rh_batch01_height_contour_fft_upper_zero_k07
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T10:43:57.481396+00:00
-- url     : https://prove2.me/theorems/da8f4cd6-8697-430f-82ad-025bec04b58b
-- title:
--   TaoFivePrimes.rh_batch01_height_contour_fft_upper_zero_k07
-- statement:
--   Exact integer evaluation of the first2048 DFT outputs proposed for the explicit Fourier polynomial on the upper rectangle edge starting atx=0. Three packed convolutions, offset removal and80-bit rounding are checked in Lean. Separate spectrum-accuracy and analytic DFT-soundness proofs are required before any contour or zero-count conclusion.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_63.hex_ea.Def_TaoFivePrimes_RHBatch01ContourInputRUpperZeroK07
import Definitions.hex_c2.hex_52.Def_TaoFivePrimes_RHBatch01ContourInputIUpperZeroK07
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_66.hex_6a.Def_TaoFivePrimes_RHBatch01ContourOutputUpperZeroK07
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_batch01_height_contour_fft_upper_zero_k07 :
  RHHighPackedFFT.output RHBatch01ContourInputRUpperZeroK07.rows.flatten RHBatch01ContourInputIUpperZeroK07.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHBatch01ContourOutputUpperZeroK07.rows.flatten := by sorry

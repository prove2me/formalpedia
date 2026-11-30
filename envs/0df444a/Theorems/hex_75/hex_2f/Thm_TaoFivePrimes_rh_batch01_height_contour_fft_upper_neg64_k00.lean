-- Prove2me | Theorems.hex_75.hex_2f.Thm_TaoFivePrimes_rh_batch01_height_contour_fft_upper_neg64_k00
-- name    : TaoFivePrimes.rh_batch01_height_contour_fft_upper_neg64_k00
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T20:00:17.434469+00:00
-- url     : https://prove2.me/theorems/752f90b8-885d-4a1f-ae6f-f502a97c9e7c
-- title:
--   TaoFivePrimes.rh_batch01_height_contour_fft_upper_neg64_k00
-- statement:
--   Exact integer evaluation of the first2048 DFT outputs proposed for the explicit Fourier polynomial on the upper rectangle edge starting atx=-64. Three packed convolutions, offset removal and80-bit rounding are checked in Lean. Separate spectrum-accuracy and analytic DFT-soundness proofs are required before any contour or zero-count conclusion.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_12.hex_39.Def_TaoFivePrimes_RHBatch01ContourInputR00
import Definitions.hex_bf.hex_6f.Def_TaoFivePrimes_RHBatch01ContourInputI00
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_fd.hex_ea.Def_TaoFivePrimes_RHBatch01ContourOutput00
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_batch01_height_contour_fft_upper_neg64_k00 :
  RHHighPackedFFT.output RHBatch01ContourInputR00.rows.flatten RHBatch01ContourInputI00.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHBatch01ContourOutput00.rows.flatten := by sorry

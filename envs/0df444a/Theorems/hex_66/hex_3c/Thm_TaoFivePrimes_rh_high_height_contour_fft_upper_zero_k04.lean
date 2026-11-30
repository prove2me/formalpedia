-- Prove2me | Theorems.hex_66.hex_3c.Thm_TaoFivePrimes_rh_high_height_contour_fft_upper_zero_k04
-- name    : TaoFivePrimes.rh_high_height_contour_fft_upper_zero_k04
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T09:40:27.494348+00:00
-- url     : https://prove2.me/theorems/663c09a5-d6f5-4130-b546-44e1b9bca429
-- title:
--   TaoFivePrimes.rh_high_height_contour_fft_upper_zero_k04
-- statement:
--   Exact integer evaluation of the first2048 DFT outputs proposed for the explicit Fourier polynomial on the upper rectangle edge starting atx=0. Three packed convolutions, offset removal and80-bit rounding are checked in Lean. Separate spectrum-accuracy and analytic DFT-soundness proofs are required before any contour or zero-count conclusion.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_d8.hex_a7.Def_TaoFivePrimes_RHHighContourInputRUpperZeroK04
import Definitions.hex_da.hex_0c.Def_TaoFivePrimes_RHHighContourInputIUpperZeroK04
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_2e.hex_ec.Def_TaoFivePrimes_RHHighContourOutputUpperZeroK04
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_high_height_contour_fft_upper_zero_k04 :
  RHHighPackedFFT.output RHHighContourInputRUpperZeroK04.rows.flatten RHHighContourInputIUpperZeroK04.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHHighContourOutputUpperZeroK04.rows.flatten := by sorry

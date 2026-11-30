-- Prove2me | Theorems.hex_57.hex_04.Thm_TaoFivePrimes_rh_high_height_real_fft_neg64
-- name    : TaoFivePrimes.rh_high_height_real_fft_neg64
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T08:13:45.524734+00:00
-- url     : https://prove2.me/theorems/57047e1c-4aa4-46c6-87ec-c39550aec2a6
-- title:
--   TaoFivePrimes.rh_high_height_real_fft_neg64
-- statement:
--   Exact integer evaluation of the first2048 DFT outputs proposed for the explicit Fourier polynomial on the real axis starting atx=-64. Three packed convolutions, offset removal and80-bit rounding are checked in Lean. Separate spectrum-accuracy and analytic DFT-soundness proofs are required before any contour or zero-count conclusion.
-- source:
--   Bluestein convolution after Platt DOI10.1090/mcom/3198. Original surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_58.hex_e4.Def_TaoFivePrimes_RHHighContourInputRRealNeg64
import Definitions.hex_d0.hex_0a.Def_TaoFivePrimes_RHHighContourInputIRealNeg64
import Definitions.hex_0d.hex_9d.Def_TaoFivePrimes_RHHighFFTChirpR
import Definitions.hex_c5.hex_01.Def_TaoFivePrimes_RHHighFFTChirpI
import Definitions.hex_4f.hex_73.Def_TaoFivePrimes_RHHighFFTChirpS
import Definitions.hex_f8.hex_be.Def_TaoFivePrimes_RHHighFFTArithmeticBase
import Definitions.hex_fb.hex_5a.Def_TaoFivePrimes_RHHighContourOutputRealNeg64
import Definitions.hex_aa.hex_71.Def_TaoFivePrimes_RHHighPackedFFT

theorem TaoFivePrimes.rh_high_height_real_fft_neg64 :
  RHHighPackedFFT.output RHHighContourInputRRealNeg64.rows.flatten RHHighContourInputIRealNeg64.rows.flatten
    RHHighFFTChirpR.rows.flatten RHHighFFTChirpI.rows.flatten RHHighFFTChirpS.rows.flatten
    RHHighFFTArithmeticBase.chirp=RHHighPackedFFT.decode RHHighContourOutputRealNeg64.rows.flatten := by sorry

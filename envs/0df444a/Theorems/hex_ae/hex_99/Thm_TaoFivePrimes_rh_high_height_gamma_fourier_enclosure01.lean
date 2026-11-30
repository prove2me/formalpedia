-- Prove2me | Theorems.hex_ae.hex_99.Thm_TaoFivePrimes_rh_high_height_gamma_fourier_enclosure01
-- name    : TaoFivePrimes.rh_high_height_gamma_fourier_enclosure01
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T08:16:07.145719+00:00
-- url     : https://prove2.me/theorems/ae99db7b-6d47-4c2f-b587-c1534776e899
-- title:
--   TaoFivePrimes.rh_high_height_gamma_fourier_enclosure01
-- statement:
--   All1954 required Fourier-integral samples of the actual normalized gamma moment of order1 are enclosed by the signed80-bit FFT outputs divided by32, with complex error at most10^(-15). This applies the accepted generic analytic bridge to exact accepted input, kernel, magnitude and convolution certificates. No endpoint sign, zero count or RH claim.
-- source:
--   Platt DOI10.1090/mcom/3198; Poisson summation and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_f4.hex_91.Def_TaoFivePrimes_RHHighSamplingFunctions
import Definitions.hex_a1.hex_81.Def_TaoFivePrimes_RHHighZetaCorrelation
import Definitions.hex_37.hex_c1.Def_TaoFivePrimes_RHHighFFTPositive01
open scoped FourierTransform

theorem TaoFivePrimes.rh_high_height_gamma_fourier_enclosure01 (m : Nat) (hm:m<1954) :
  let p:=RHHighZetaCorrelation.signed RHHighFFTPositive01.rows.flatten m
  ‖𝓕 (RHHighSamplingFunctions.moment 3289999936 1) ((m:ℝ)/512)-
    ((p.1:ℂ)+(p.2:ℂ)*Complex.I)/(2:ℂ)^85‖≤1/10^15 := by sorry

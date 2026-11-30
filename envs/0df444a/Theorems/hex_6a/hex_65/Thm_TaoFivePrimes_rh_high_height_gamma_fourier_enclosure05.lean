-- Prove2me | Theorems.hex_6a.hex_65.Thm_TaoFivePrimes_rh_high_height_gamma_fourier_enclosure05
-- name    : TaoFivePrimes.rh_high_height_gamma_fourier_enclosure05
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T08:38:14.028505+00:00
-- url     : https://prove2.me/theorems/6a65c787-17fb-4e14-99d7-1fca54cef991
-- title:
--   TaoFivePrimes.rh_high_height_gamma_fourier_enclosure05
-- statement:
--   All1954 required Fourier-integral samples of the actual normalized gamma moment of order5 are enclosed by the signed80-bit FFT outputs divided by32, with complex error at most10^(-15). This applies the accepted generic analytic bridge to exact accepted input, kernel, magnitude and convolution certificates. No endpoint sign, zero count or RH claim.
-- source:
--   Platt DOI10.1090/mcom/3198; Poisson summation and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_f4.hex_91.Def_TaoFivePrimes_RHHighSamplingFunctions
import Definitions.hex_a1.hex_81.Def_TaoFivePrimes_RHHighZetaCorrelation
import Definitions.hex_65.hex_d3.Def_TaoFivePrimes_RHHighFFTPositive05
open scoped FourierTransform

theorem TaoFivePrimes.rh_high_height_gamma_fourier_enclosure05 (m : Nat) (hm:m<1954) :
  let p:=RHHighZetaCorrelation.signed RHHighFFTPositive05.rows.flatten m
  ‖𝓕 (RHHighSamplingFunctions.moment 3289999936 5) ((m:ℝ)/512)-
    ((p.1:ℂ)+(p.2:ℂ)*Complex.I)/(2:ℂ)^85‖≤1/10^15 := by sorry

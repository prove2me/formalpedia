-- Prove2me | Theorems.hex_7f.hex_39.Thm_TaoFivePrimes_rh_high_height_gamma_fourier_enclosure17
-- name    : TaoFivePrimes.rh_high_height_gamma_fourier_enclosure17
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T11:14:16.490271+00:00
-- url     : https://prove2.me/theorems/7f391e88-9db6-4f7b-af93-96186b43e0b6
-- title:
--   TaoFivePrimes.rh_high_height_gamma_fourier_enclosure17
-- statement:
--   All1954 required Fourier-integral samples of the actual normalized gamma moment of order17 are enclosed by the signed80-bit FFT outputs divided by32, with complex error at most10^(-15). This applies the accepted generic analytic bridge to exact accepted input, kernel, magnitude and convolution certificates. No endpoint sign, zero count or RH claim.
-- source:
--   Platt DOI10.1090/mcom/3198; Poisson summation and Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_f4.hex_91.Def_TaoFivePrimes_RHHighSamplingFunctions
import Definitions.hex_a1.hex_81.Def_TaoFivePrimes_RHHighZetaCorrelation
import Definitions.hex_7d.hex_3c.Def_TaoFivePrimes_RHHighFFTPositive17
open scoped FourierTransform

theorem TaoFivePrimes.rh_high_height_gamma_fourier_enclosure17 (m : Nat) (hm:m<1954) :
  let p:=RHHighZetaCorrelation.signed RHHighFFTPositive17.rows.flatten m
  ‖𝓕 (RHHighSamplingFunctions.moment 3289999936 17) ((m:ℝ)/512)-
    ((p.1:ℂ)+(p.2:ℂ)*Complex.I)/(2:ℂ)^85‖≤1/10^15 := by sorry

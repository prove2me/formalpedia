-- Prove2me | Theorems.hex_6b.hex_a0.Thm_TaoFivePrimes_rh_high_height_contour_jet_upper_neg64_k07
-- name    : TaoFivePrimes.rh_high_height_contour_jet_upper_neg64_k07
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T10:55:28.806165+00:00
-- url     : https://prove2.me/theorems/6ba015ab-6acd-42e9-8dfa-3675e8373392
-- title:
--   TaoFivePrimes.rh_high_height_contour_jet_upper_neg64_k07
-- statement:
--   All2048 actual polynomial Taylor coefficients of order7 on the upper contour grid starting atx=-64 are enclosed by the decoded FFT outputs with error at most10^(-12). Combines accepted exact reference/input/convolution certificates with the accepted generic analytic bridge. No winding, zero count or RH assertion.
-- source:
--   Platt DOI10.1090/mcom/3198; Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_c2.hex_12.Def_TaoFivePrimes_RHHighPolynomialJet
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_13.hex_20.Def_TaoFivePrimes_RHHighContourOutputUpperNeg64K07

theorem TaoFivePrimes.rh_high_height_contour_jet_upper_neg64_k07 (j : Nat) (hj:j<2048) :
 ‖RHHighPolynomialJet.jet (-64+(1/2:ℂ)*Complex.I+(j:ℂ)/32) (1/32) 7-
 RHHighContourVector.value (RHHighContourVector.decode (((RHHighContourOutputUpperNeg64K07.rows.flatten)[j]?).getD 0))‖≤1/10^12 := by sorry

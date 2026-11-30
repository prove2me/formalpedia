-- Prove2me | Theorems.hex_b1.hex_1d.Thm_TaoFivePrimes_rh_high_height_contour_reference_upper_zero_k04
-- name    : TaoFivePrimes.rh_high_height_contour_reference_upper_zero_k04
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T06:46:55.865867+00:00
-- url     : https://prove2.me/theorems/b11d4471-b7d4-4641-a4a8-865773855d7c
-- title:
--   TaoFivePrimes.rh_high_height_contour_reference_upper_zero_k04
-- statement:
--   Exact integer comparison of2048 proposed80-bit contour coefficients to the128-bit rational reference at start0, order4. Sixty-four independent16-index ordinary kernel checks bound each component difference by2^52. This is finite arithmetic; the analytic accuracy of the rational reference is a separate theorem.
-- source:
--   Existing Platt Fourier construction, DOI10.1090/mcom/3198. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_47.hex_90.Def_TaoFivePrimes_RHHighContourCoefficient
import Definitions.hex_b6.hex_bf.Def_TaoFivePrimes_RHHighContourSpectrumUpperZeroK04

theorem TaoFivePrimes.rh_high_height_contour_reference_upper_zero_k04 :
  ∀ m:Nat,1 ≤ m ∧ m≤1024 → ∀ positive:Bool,
  let a:=RHHighContourCoefficientData.coefficient ⟨1,by decide⟩ positive m 4
  let b:=RHHighContourCoefficientData.proposed RHHighContourSpectrumUpperZeroK04.rows.flatten positive m
  |a.1-b.1*2^48|≤(2:Int)^52 ∧ |a.2-b.2*2^48|≤(2:Int)^52 := by sorry

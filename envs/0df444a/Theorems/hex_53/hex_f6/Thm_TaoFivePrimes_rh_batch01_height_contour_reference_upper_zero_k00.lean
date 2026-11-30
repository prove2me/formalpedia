-- Prove2me | Theorems.hex_53.hex_f6.Thm_TaoFivePrimes_rh_batch01_height_contour_reference_upper_zero_k00
-- name    : TaoFivePrimes.rh_batch01_height_contour_reference_upper_zero_k00
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T20:07:15.259502+00:00
-- url     : https://prove2.me/theorems/53f6a9a6-65b9-4897-9582-b8a41ff3eb66
-- title:
--   TaoFivePrimes.rh_batch01_height_contour_reference_upper_zero_k00
-- statement:
--   Exact integer comparison of2048 proposed80-bit contour coefficients to the128-bit rational reference at start0, order0. Sixty-four independent16-index ordinary kernel checks bound each component difference by2^52. This is finite arithmetic; the analytic accuracy of the rational reference is a separate theorem.
-- source:
--   Existing Platt Fourier construction, DOI10.1090/mcom/3198. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_a9.hex_2f.Def_TaoFivePrimes_RHBatch01ContourCoefficient
import Definitions.hex_42.hex_14.Def_TaoFivePrimes_RHBatch01ContourSpectrumUpperZeroK00

theorem TaoFivePrimes.rh_batch01_height_contour_reference_upper_zero_k00 :
  ∀ m:Nat,1 ≤ m ∧ m≤1024 → ∀ positive:Bool,
  let a:=RHBatch01ContourCoefficientData.coefficient ⟨1,by decide⟩ positive m 0
  let b:=RHBatch01ContourCoefficientData.proposed RHBatch01ContourSpectrumUpperZeroK00.rows.flatten positive m
  |a.1-b.1*2^48|≤(2:Int)^52 ∧ |a.2-b.2*2^48|≤(2:Int)^52 := by sorry

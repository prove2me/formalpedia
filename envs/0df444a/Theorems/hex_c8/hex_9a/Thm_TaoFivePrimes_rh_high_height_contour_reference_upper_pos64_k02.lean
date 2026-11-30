-- Prove2me | Theorems.hex_c8.hex_9a.Thm_TaoFivePrimes_rh_high_height_contour_reference_upper_pos64_k02
-- name    : TaoFivePrimes.rh_high_height_contour_reference_upper_pos64_k02
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T07:41:17.774328+00:00
-- url     : https://prove2.me/theorems/c89a7952-90a6-4f01-8b21-9c23f62fd781
-- title:
--   TaoFivePrimes.rh_high_height_contour_reference_upper_pos64_k02
-- statement:
--   Exact integer comparison of2048 proposed80-bit contour coefficients to the128-bit rational reference at start64, order2. Sixty-four independent16-index ordinary kernel checks bound each component difference by2^52. This is finite arithmetic; the analytic accuracy of the rational reference is a separate theorem.
-- source:
--   Existing Platt Fourier construction, DOI10.1090/mcom/3198. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_47.hex_90.Def_TaoFivePrimes_RHHighContourCoefficient
import Definitions.hex_8d.hex_00.Def_TaoFivePrimes_RHHighContourSpectrumUpperPos64K02

theorem TaoFivePrimes.rh_high_height_contour_reference_upper_pos64_k02 :
  ∀ m:Nat,1 ≤ m ∧ m≤1024 → ∀ positive:Bool,
  let a:=RHHighContourCoefficientData.coefficient ⟨2,by decide⟩ positive m 2
  let b:=RHHighContourCoefficientData.proposed RHHighContourSpectrumUpperPos64K02.rows.flatten positive m
  |a.1-b.1*2^48|≤(2:Int)^52 ∧ |a.2-b.2*2^48|≤(2:Int)^52 := by sorry

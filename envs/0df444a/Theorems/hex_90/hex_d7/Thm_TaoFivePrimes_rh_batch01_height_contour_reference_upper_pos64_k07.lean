-- Prove2me | Theorems.hex_90.hex_d7.Thm_TaoFivePrimes_rh_batch01_height_contour_reference_upper_pos64_k07
-- name    : TaoFivePrimes.rh_batch01_height_contour_reference_upper_pos64_k07
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T10:53:31.461254+00:00
-- url     : https://prove2.me/theorems/90d7aba4-414f-4ca5-9d91-c98ed13108fc
-- title:
--   TaoFivePrimes.rh_batch01_height_contour_reference_upper_pos64_k07
-- statement:
--   Exact integer comparison of2048 proposed80-bit contour coefficients to the128-bit rational reference at start64, order7. Sixty-four independent16-index ordinary kernel checks bound each component difference by2^52. This is finite arithmetic; the analytic accuracy of the rational reference is a separate theorem.
-- source:
--   Existing Platt Fourier construction, DOI10.1090/mcom/3198. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_a9.hex_2f.Def_TaoFivePrimes_RHBatch01ContourCoefficient
import Definitions.hex_1e.hex_5f.Def_TaoFivePrimes_RHBatch01ContourSpectrumUpperPos64K07

theorem TaoFivePrimes.rh_batch01_height_contour_reference_upper_pos64_k07 :
  ∀ m:Nat,1 ≤ m ∧ m≤1024 → ∀ positive:Bool,
  let a:=RHBatch01ContourCoefficientData.coefficient ⟨2,by decide⟩ positive m 7
  let b:=RHBatch01ContourCoefficientData.proposed RHBatch01ContourSpectrumUpperPos64K07.rows.flatten positive m
  |a.1-b.1*2^48|≤(2:Int)^52 ∧ |a.2-b.2*2^48|≤(2:Int)^52 := by sorry

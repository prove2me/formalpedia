-- Prove2me | Theorems.hex_da.hex_ab.Thm_TaoFivePrimes_rh_batch01_height_contour_reference_upper_pos64_k01
-- name    : TaoFivePrimes.rh_batch01_height_contour_reference_upper_pos64_k01
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T21:32:07.254899+00:00
-- url     : https://prove2.me/theorems/daab3197-fe04-4a55-8ea3-60a3dd64318e
-- title:
--   TaoFivePrimes.rh_batch01_height_contour_reference_upper_pos64_k01
-- statement:
--   Exact integer comparison of2048 proposed80-bit contour coefficients to the128-bit rational reference at start64, order1. Sixty-four independent16-index ordinary kernel checks bound each component difference by2^52. This is finite arithmetic; the analytic accuracy of the rational reference is a separate theorem.
-- source:
--   Existing Platt Fourier construction, DOI10.1090/mcom/3198. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_a9.hex_2f.Def_TaoFivePrimes_RHBatch01ContourCoefficient
import Definitions.hex_2f.hex_8c.Def_TaoFivePrimes_RHBatch01ContourSpectrumUpperPos64K01

theorem TaoFivePrimes.rh_batch01_height_contour_reference_upper_pos64_k01 :
  ∀ m:Nat,1 ≤ m ∧ m≤1024 → ∀ positive:Bool,
  let a:=RHBatch01ContourCoefficientData.coefficient ⟨2,by decide⟩ positive m 1
  let b:=RHBatch01ContourCoefficientData.proposed RHBatch01ContourSpectrumUpperPos64K01.rows.flatten positive m
  |a.1-b.1*2^48|≤(2:Int)^52 ∧ |a.2-b.2*2^48|≤(2:Int)^52 := by sorry

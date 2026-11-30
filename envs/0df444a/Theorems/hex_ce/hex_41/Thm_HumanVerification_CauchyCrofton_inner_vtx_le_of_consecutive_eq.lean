-- Prove2me | Theorems.hex_ce.hex_41.Thm_HumanVerification_CauchyCrofton_inner_vtx_le_of_consecutive_eq
-- name    : HumanVerification.CauchyCrofton.inner_vtx_le_of_consecutive_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:43:56.596639+00:00
-- url     : https://prove2.me/theorems/ce413da3-195f-59e6-9f61-9114295a4c56
-- title:
--   Cauchy Crofton: inner vtx le of consecutive eq
-- statement:
--   **Supporting-line property (abstract form).** If a linear functional takes the same positive
--   value `d` at two consecutive vertices, then it is `≤ d` on every vertex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L306-L371
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L306-L371

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}

theorem HumanVerification.CauchyCrofton.inner_vtx_le_of_consecutive_eq
    (h0 : (0 : Point2) ∈ interior (K : Set Point2)) {j : ℤ} {n : Point2} {d : ℝ}
    (hd : 0 < d) (h1 : (inner ℝ (vtx K A j) n : ℝ) = d)
    (h2 : (inner ℝ (vtx K A (j + 1)) n : ℝ) = d) (k : ℤ) :
    (inner ℝ (vtx K A k) n : ℝ) ≤ d := by sorry

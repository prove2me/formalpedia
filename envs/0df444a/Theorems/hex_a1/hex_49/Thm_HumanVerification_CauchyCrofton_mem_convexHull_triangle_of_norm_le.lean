-- Prove2me | Theorems.hex_a1.hex_49.Thm_HumanVerification_CauchyCrofton_mem_convexHull_triangle_of_norm_le
-- name    : HumanVerification.CauchyCrofton.mem_convexHull_triangle_of_norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:30.651676+00:00
-- url     : https://prove2.me/theorems/a1494b2f-c38e-5a90-8591-b66bd3f06f98
-- title:
--   Cauchy Crofton: mem convex Hull triangle of norm le
-- statement:
--   **Chord estimate.** A point of the plane whose direction lies in the angular sector
--   `[α, γ]` and whose norm is at most `L * cos ((γ - α)/2)` lies in the triangle spanned by the
--   origin and two points of radius at least `L` in the directions `α` and `γ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonApproximation.lean#L69-L193
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonApproximation.lean#L69-L193

import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Definitions.hex_a5.hex_31.Def_HumanVerification_CauchyCrofton_PolygonApproximation
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton

theorem HumanVerification.CauchyCrofton.mem_convexHull_triangle_of_norm_le {α γ t : ℝ} (hαt : α ≤ t) (htγ : t ≤ γ)
    (hlt : γ - α < Real.pi) {a b L s : ℝ} (hL : 0 < L) (ha : L ≤ a) (hb : L ≤ b)
    (hs : 0 ≤ s) (hsle : s ≤ L * Real.cos ((γ - α) / 2)) :
    s • circleVec t ∈ convexHull ℝ ({0, a • circleVec α, b • circleVec γ} : Set Point2) := by sorry

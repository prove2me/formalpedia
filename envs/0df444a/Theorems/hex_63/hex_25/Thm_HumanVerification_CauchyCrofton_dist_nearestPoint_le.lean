-- Prove2me | Theorems.hex_63.hex_25.Thm_HumanVerification_CauchyCrofton_dist_nearestPoint_le
-- name    : HumanVerification.CauchyCrofton.dist_nearestPoint_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:04:27.545183+00:00
-- url     : https://prove2.me/theorems/6325204b-eada-5685-8e5b-21aa0b7b6c94
-- title:
--   Cauchy Crofton: dist nearest Point le
-- statement:
--   The metric projection onto a closed convex set is nonexpansive.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/NearestProjection.lean#L47-L68
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/NearestProjection.lean#L47-L68

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Definitions.hex_e3.hex_e5.Def_HumanVerification_CauchyCrofton_NearestProjection
set_option autoImplicit true
open Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton

theorem HumanVerification.CauchyCrofton.dist_nearestPoint_le (K : Body) (x y : Point2) :
    dist (nearestPoint K x) (nearestPoint K y) ≤ dist x y := by sorry

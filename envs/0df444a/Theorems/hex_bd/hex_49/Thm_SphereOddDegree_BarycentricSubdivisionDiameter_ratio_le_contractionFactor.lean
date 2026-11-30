-- Prove2me | Theorems.hex_bd.hex_49.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_ratio_le_contractionFactor
-- name    : SphereOddDegree.BarycentricSubdivisionDiameter.ratio_le_contractionFactor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:36:47.398077+00:00
-- url     : https://prove2.me/theorems/bd491c24-d9c8-5c5a-920d-dad0cb579d4d
-- title:
--   Barycentric Subdivision Diameter: ratio le contraction Factor
-- statement:
--   The Barycentric Subdivision Diameter construction uses the ratio le contraction Factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L68-L70
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L68-L70

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter

theorem SphereOddDegree.BarycentricSubdivisionDiameter.ratio_le_contractionFactor {l n : ℕ} (h : l ≤ n) :
    (l : ℝ) / (l + 1) ≤ contractionFactor n := by sorry

-- Prove2me | Theorems.hex_99.hex_ae.Thm_RMT_norm_eq_one_of_mem_euclideanUnitSphere
-- name    : RMT.norm_eq_one_of_mem_euclideanUnitSphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:30:28.98983+00:00
-- url     : https://prove2.me/theorems/99ae5c18-ccc1-53a0-9b88-ef2d2fc43732
-- title:
--   RMT: norm eq one of mem euclidean Unit Sphere
-- statement:
--   The RMT construction uses the norm eq one of mem euclidean Unit Sphere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L508-L511
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L508-L511

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]

theorem RMT.norm_eq_one_of_mem_euclideanUnitSphere {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ euclideanUnitSphere n) :
    ‖x‖ = 1 := by sorry

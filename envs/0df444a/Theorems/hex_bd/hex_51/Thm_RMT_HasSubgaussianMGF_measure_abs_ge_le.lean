-- Prove2me | Theorems.hex_bd.hex_51.Thm_RMT_HasSubgaussianMGF_measure_abs_ge_le
-- name    : RMT.HasSubgaussianMGF.measure_abs_ge_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:29:44.297522+00:00
-- url     : https://prove2.me/theorems/bd51d030-ed4b-5fd9-b8e3-5d7f7d038ab6
-- title:
--   Has Subgaussian MGF: measure abs ge le
-- statement:
--   Two-sided tail bound from an MGF sub-Gaussian certificate.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2156-L2201
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2156-L2201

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

theorem RMT.HasSubgaussianMGF.measure_abs_ge_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {σ u : ℝ} (hσ : 0 < σ)
    (hX : HasSubgaussianMGF X ⟨σ ^ 2, sq_nonneg σ⟩ μ) (hu : 0 < u) :
    (μ {ω | u ≤ |X ω|}).toReal ≤ 2 * exp (-u ^ 2 / (2 * σ ^ 2)) := by sorry

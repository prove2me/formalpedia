-- Prove2me | Theorems.hex_76.hex_4b.Thm_Ehrhart_ArbitraryBodyOneSidedAngularResolventDefect_sourceFreeAngularCentered_mem_resolventDefect_range_closure
-- name    : Ehrhart.ArbitraryBodyOneSidedAngularResolventDefect.sourceFreeAngularCentered_mem_resolventDefect_range_closure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:58.667884+00:00
-- url     : https://prove2.me/theorems/764b05e7-6907-4673-b3d4-dba33b37ce54
-- title:
--   Ehrhart.ArbitraryBodyOneSidedAngularResolventDefect.sourceFreeAngularCentered_mem_resolventDefect_range_closure
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | EhrhartVolumeInequality | external Lean 4.33.1 validation; bundle SHA256 7150ea60aef8441515028279454832b05d0f964f3966505d147b2c1d8afe9763

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.ArbitraryBodyOneSidedAngularResolventDefect
open Set Function Filter MeasureTheory Matrix
open WeightedTorusHilbert JetEnvelopeSlopeConvergence LogPartitionConvexity WeightedTorusDolbeault
open WeightedTorusBrascampLieb ArbitraryBodyOneSidedAngularWeightedKernel
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace
  Topology ContDiff

theorem Ehrhart.ArbitraryBodyOneSidedAngularResolventDefect.sourceFreeAngularCentered_mem_resolventDefect_range_closure
    {n : ℕ} (K : CenteredBody n)
    {a : LogTorus n → ℝ}
    [IsFiniteMeasure (angularWeightedTorusMeasure a)]
    (ha : Continuous a)
    {C : ℝ}
    (hupper : ∀ q : LogTorus n,
      a q ≤ SupportFunction.supportFunction
        K.carrier q.1 + C)
    (f : angularWeightedScalarL2 a)
    (hf : (∫ q : LogTorus n,
      f q ∂(angularWeightedTorusMeasure a)) = 0) :
    f ∈ ((ContinuousLinearMap.id ℂ (angularWeightedScalarL2 a) -
      angularWeakScalarResolventCLM a).range).topologicalClosure := by sorry

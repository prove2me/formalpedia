-- Prove2me | Theorems.hex_cb.hex_0c.Thm_GroundTheory_Automorphic_exists_eq_conv_of_isLocallyConstant
-- name    : GroundTheory.Automorphic.exists_eq_conv_of_isLocallyConstant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:25:01.280208+00:00
-- url     : https://prove2.me/theorems/cb0ca071-546d-5be3-97e4-5d3085469866
-- title:
--   Automorphic: exists eq conv of is Locally Constant
-- statement:
--   The Automorphic construction uses the exists eq conv of is Locally Constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaConvolution.lean#L227-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaConvolution.lean#L227-L240

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Definitions.hex_a2.hex_bd.Def_GroundTheory_AutomorphicForms_KernelTraceComp
import Definitions.hex_cf.hex_95.Def_GroundTheory_AutomorphicForms_LocallyConstantCompact
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
variable [TotallyDisconnectedSpace G]

theorem GroundTheory.Automorphic.exists_eq_conv_of_isLocallyConstant [μ.IsOpenPosMeasure]
    (f : CompactlySupportedContinuousMap G ℂ) (hf : IsLocallyConstant (f : G → ℂ)) :
    ∃ f₁ f₂ : CompactlySupportedContinuousMap G ℂ, f = conv μ f₁ f₂ := by sorry

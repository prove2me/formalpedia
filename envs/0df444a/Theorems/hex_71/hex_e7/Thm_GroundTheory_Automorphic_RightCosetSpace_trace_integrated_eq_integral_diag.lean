-- Prove2me | Theorems.hex_71.hex_e7.Thm_GroundTheory_Automorphic_RightCosetSpace_trace_integrated_eq_integral_diag
-- name    : GroundTheory.Automorphic.RightCosetSpace.trace_integrated_eq_integral_diag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:25:01.206512+00:00
-- url     : https://prove2.me/theorems/71e7504f-7828-5f75-ba89-3f8e73882749
-- title:
--   Right Coset Space: trace integrated eq integral diag
-- statement:
--   The Right Coset Space construction uses the trace integrated eq integral diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaGeometric.lean#L92-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaGeometric.lean#L92-L97

import Mathlib
import Definitions.hex_51.hex_c4.Def_GroundTheory_AutomorphicForms_KernelTrace
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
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
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
variable (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
variable [CompactSpace (RightCosetSpace Γ)]

theorem GroundTheory.Automorphic.RightCosetSpace.trace_integrated_eq_integral_diag (f : CompactlySupportedContinuousMap G ℂ)
    (hf : IsTraceClass ((rightRegularRep Γ μ).integrated μ (UnitaryRep.ccToL1 μ f))) :
    trace ((rightRegularRep Γ μ).integrated μ (UnitaryRep.ccToL1 μ f)) =
      ∫ x, quotientKernel Γ f (x, x) ∂quotientMeasure Γ μ := by sorry

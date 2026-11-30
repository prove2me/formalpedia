-- Prove2me | Theorems.hex_d9.hex_f2.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_conv
-- name    : GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_conv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:25:01.171489+00:00
-- url     : https://prove2.me/theorems/d9f28a65-c5c0-55e3-8f87-bf0a0cad269f
-- title:
--   Right Coset Space: quotient Kernel C conv
-- statement:
--   The Right Coset Space construction uses the quotient Kernel C conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaConvolution.lean#L147-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaConvolution.lean#L147-L152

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
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
variable (μ : Measure G) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
variable [CompactSpace (RightCosetSpace Γ)]

theorem GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_conv (f₁ f₂ : CompactlySupportedContinuousMap G ℂ) :
    quotientKernelC Γ (conv μ f₁ f₂) =
      compKernel (quotientMeasure Γ μ) (quotientKernelC Γ f₁) (quotientKernelC Γ f₂) := by sorry

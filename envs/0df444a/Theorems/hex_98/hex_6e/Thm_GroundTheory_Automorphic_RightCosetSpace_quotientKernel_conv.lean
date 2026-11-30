-- Prove2me | Theorems.hex_98.hex_6e.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_conv
-- name    : GroundTheory.Automorphic.RightCosetSpace.quotientKernel_conv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:25:01.49832+00:00
-- url     : https://prove2.me/theorems/986e1788-2b44-599f-a209-cb4bd80d1e02
-- title:
--   Right Coset Space: quotient Kernel conv
-- statement:
--   The Right Coset Space construction uses the quotient Kernel conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaConvolution.lean#L84-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaConvolution.lean#L84-L135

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

theorem GroundTheory.Automorphic.RightCosetSpace.quotientKernel_conv (f₁ f₂ : CompactlySupportedContinuousMap G ℂ)
    (x z : RightCosetSpace Γ) :
    quotientKernel Γ (conv μ f₁ f₂) (x, z) =
      ∫ y, quotientKernel Γ f₁ (x, y) * quotientKernel Γ f₂ (y, z) ∂quotientMeasure Γ μ := by sorry

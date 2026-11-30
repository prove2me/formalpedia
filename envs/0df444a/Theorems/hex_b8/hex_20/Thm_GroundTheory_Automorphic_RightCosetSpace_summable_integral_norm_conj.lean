-- Prove2me | Theorems.hex_b8.hex_20.Thm_GroundTheory_Automorphic_RightCosetSpace_summable_integral_norm_conj
-- name    : GroundTheory.Automorphic.RightCosetSpace.summable_integral_norm_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:55:35.685132+00:00
-- url     : https://prove2.me/theorems/b820334a-c6ee-5a2a-bc13-b91afef91384
-- title:
--   Right Coset Space: summable integral norm conj
-- statement:
--   The Right Coset Space construction uses the summable integral norm conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaGeometric.lean#L145-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaGeometric.lean#L145-L157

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
omit [μ.IsMulRightInvariant]

theorem GroundTheory.Automorphic.RightCosetSpace.summable_integral_norm_conj (f : CompactlySupportedContinuousMap G ℂ) :
    Summable fun γ : Γ => ∫ x in fundamentalDomain Γ, ‖f (x⁻¹ * γ * x)‖ ∂μ := by sorry

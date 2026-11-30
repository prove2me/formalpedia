-- Prove2me | Theorems.hex_6c.hex_6d.Thm_GroundTheory_Automorphic_RightCosetSpace_integral_quotientMeasure
-- name    : GroundTheory.Automorphic.RightCosetSpace.integral_quotientMeasure
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:16:47.936189+00:00
-- url     : https://prove2.me/theorems/6c6d9f9f-d6ce-5351-865c-117a8d9b80e9
-- title:
--   Right Coset Space: integral quotient Measure
-- statement:
--   The Right Coset Space construction uses the integral quotient Measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientMeasure.lean#L332-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientMeasure.lean#L332-L337

import Mathlib
import Definitions.hex_70.hex_17.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RightCosetSpaceCompact
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set TopologicalSpace
open scoped ENNReal Pointwise Uniformity
open GroundTheory GroundTheory.Automorphic
noncomputable section
variable {G : Type*} [Group G]
open GroundTheory.Automorphic.RightCosetSpace
variable (Γ : Subgroup G)
variable {Γ}
variable (Γ)
variable {Γ}
variable (Γ)
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [DiscreteTopology Γ]
variable [LocallyCompactSpace G] [T2Space G]
variable (μ : Measure G)

theorem GroundTheory.Automorphic.RightCosetSpace.integral_quotientMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : RightCosetSpace Γ → E) :
    ∫ x, h x ∂quotientMeasure Γ μ = ∫ g in fundamentalDomain Γ, h (mk Γ g) ∂μ := by sorry

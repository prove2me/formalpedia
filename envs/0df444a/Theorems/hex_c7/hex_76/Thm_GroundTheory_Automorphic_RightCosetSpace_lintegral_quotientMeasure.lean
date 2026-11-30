-- Prove2me | Theorems.hex_c7.hex_76.Thm_GroundTheory_Automorphic_RightCosetSpace_lintegral_quotientMeasure
-- name    : GroundTheory.Automorphic.RightCosetSpace.lintegral_quotientMeasure
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:52:12.328715+00:00
-- url     : https://prove2.me/theorems/c7763ae9-f327-5f2c-b82c-61eb83e76243
-- title:
--   Right Coset Space: lintegral quotient Measure
-- statement:
--   The Right Coset Space construction uses the lintegral quotient Measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientMeasure.lean#L339-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientMeasure.lean#L339-L343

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

theorem GroundTheory.Automorphic.RightCosetSpace.lintegral_quotientMeasure (h : RightCosetSpace Γ → ℝ≥0∞) :
    ∫⁻ x, h x ∂quotientMeasure Γ μ = ∫⁻ g in fundamentalDomain Γ, h (mk Γ g) ∂μ := by sorry

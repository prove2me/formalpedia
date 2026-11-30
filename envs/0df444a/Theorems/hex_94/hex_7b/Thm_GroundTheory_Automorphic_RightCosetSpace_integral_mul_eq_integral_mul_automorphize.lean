-- Prove2me | Theorems.hex_94.hex_7b.Thm_GroundTheory_Automorphic_RightCosetSpace_integral_mul_eq_integral_mul_automorphize
-- name    : GroundTheory.Automorphic.RightCosetSpace.integral_mul_eq_integral_mul_automorphize
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:47:05.79898+00:00
-- url     : https://prove2.me/theorems/947b5131-20ad-52ae-acae-78de72ce193d
-- title:
--   Right Coset Space: integral mul eq integral mul automorphize
-- statement:
--   The Right Coset Space construction uses the integral mul eq integral mul automorphize property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientMeasure.lean#L459-L465
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientMeasure.lean#L459-L465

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
variable {Γ} [μ.IsMulLeftInvariant]

theorem GroundTheory.Automorphic.RightCosetSpace.integral_mul_eq_integral_mul_automorphize {𝕜 : Type*} [RCLike 𝕜] {f : G → 𝕜}
    {φ : RightCosetSpace Γ → 𝕜} (h : Integrable (fun g ↦ φ (mk Γ g) * f g) μ) :
    ∫ g, φ (mk Γ g) * f g ∂μ = ∫ x, φ x * MulAction.automorphize f x ∂quotientMeasure Γ μ := by sorry

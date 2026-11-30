-- Prove2me | Theorems.hex_ba.hex_95.Thm_GroundTheory_Automorphic_RightCosetSpace_lintegral_eq_lintegral_automorphize
-- name    : GroundTheory.Automorphic.RightCosetSpace.lintegral_eq_lintegral_automorphize
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:46:58.934323+00:00
-- url     : https://prove2.me/theorems/ba956499-9798-5ab2-96f7-4fb3ba1a19f4
-- title:
--   Right Coset Space: lintegral eq lintegral automorphize
-- statement:
--   The Right Coset Space construction uses the lintegral eq lintegral automorphize property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientMeasure.lean#L436-L442
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/QuotientMeasure.lean#L436-L442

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

theorem GroundTheory.Automorphic.RightCosetSpace.lintegral_eq_lintegral_automorphize {f : G → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ g, f g ∂μ = ∫⁻ x, MulAction.automorphize f x ∂quotientMeasure Γ μ := by sorry

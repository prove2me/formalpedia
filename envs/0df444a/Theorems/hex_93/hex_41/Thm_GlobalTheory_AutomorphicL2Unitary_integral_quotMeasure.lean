-- Prove2me | Theorems.hex_93.hex_41.Thm_GlobalTheory_AutomorphicL2Unitary_integral_quotMeasure
-- name    : GlobalTheory.AutomorphicL2Unitary.integral_quotMeasure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:14:27.742958+00:00
-- url     : https://prove2.me/theorems/9341befb-6941-5b2b-a027-1b02e4e00495
-- title:
--   Automorphic L2 Unitary: integral quot Measure
-- statement:
--   The Automorphic L2 Unitary construction uses the integral quot Measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/AestronglyMeasurableQuotMeasureIffLift.lean#L384-L388
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/AestronglyMeasurableQuotMeasureIffLift.lean#L384-L388

import Mathlib
import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHilbertSchmidtOfFiniteDimensional
import Definitions.hex_78.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SchurOrthogonalitySquareIntegrable
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_30.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DiscreteTopologyRationalPointsHermitianSpace
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.AutomorphicL2Unitary
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
variable {Γ} {μ : Measure G} {𝓕 : Set G}
variable [μ.IsMulLeftInvariant]

theorem GlobalTheory.AutomorphicL2Unitary.integral_quotMeasure {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (h : IsFundamentalDomain Γ 𝓕 μ)
    (F : Quot Γ → X) : ∫ q, F q ∂quotMeasure Γ μ = ∫ g in 𝓕, F (mk Γ g) ∂μ := by sorry

-- Prove2me | Theorems.hex_64.hex_29.Thm_GlobalTheory_AutomorphicL2Unitary_isIrredSubrep_const
-- name    : GlobalTheory.AutomorphicL2Unitary.isIrredSubrep_const
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:14:06.677136+00:00
-- url     : https://prove2.me/theorems/64296323-0d5b-5820-b7a3-a88a7e143d0f
-- title:
--   Automorphic L2 Unitary: is Irred Subrep const
-- statement:
--   The Automorphic L2 Unitary construction uses the is Irred Subrep const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/AestronglyMeasurableQuotMeasureIffLift.lean#L567-L573
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/AestronglyMeasurableQuotMeasureIffLift.lean#L567-L573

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
  [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G)
variable {Γ μ} {𝓕 : Set G} {φ ψ : G → ℂ}
variable [μ.IsMulLeftInvariant]
variable [μ.IsMulRightInvariant]

theorem GlobalTheory.AutomorphicL2Unitary.isIrredSubrep_const [IsFiniteMeasure (quotMeasure Γ μ)] [NeZero μ] :
    IsIrredSubrep (R Γ μ) (ℂ ∙ (memL2_const (Γ := Γ) (μ := μ) 1).toL2) := by sorry

-- Prove2me | Theorems.hex_c6.hex_1f.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_coe_repOp_rep
-- name    : GlobalTheory.AutomorphicL2Unitary.IsSubrep.coe_repOp_rep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:14:21.28148+00:00
-- url     : https://prove2.me/theorems/c61f5923-54fc-5702-b094-377cc79c4745
-- title:
--   Is Subrep: coe rep Op rep
-- statement:
--   The Is Subrep construction uses the coe rep Op rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/AestronglyMeasurableQuotMeasureIffLift.lean#L138-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/AestronglyMeasurableQuotMeasureIffLift.lean#L138-L147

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
variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {π : G →* (H →L[ℂ] H)} {W U : Submodule ℂ H}
variable [CompleteSpace H] [TopologicalSpace G]
variable [MeasurableSpace G] {μ : Measure G} {f : G → ℂ}
omit [TopologicalSpace G]

theorem GlobalTheory.AutomorphicL2Unitary.IsSubrep.coe_repOp_rep (hW : IsSubrep π W) {T : H →L[ℂ] H} (hT : IsRepOp π μ f T) :
    IsRepOp hW.rep μ f (repOp hW.rep μ f) ∧ ∀ v : W, (repOp hW.rep μ f v : H) = T v := by sorry

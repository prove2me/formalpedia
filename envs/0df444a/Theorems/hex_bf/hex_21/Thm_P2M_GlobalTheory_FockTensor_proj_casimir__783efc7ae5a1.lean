-- Prove2me | Theorems.hex_bf.hex_21.Thm_P2M_GlobalTheory_FockTensor_proj_casimir__783efc7ae5a1
-- name    : P2M_GlobalTheory_FockTensor_proj_casimir__783efc7ae5a1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:06:16.180453+00:00
-- url     : https://prove2.me/theorems/bf217401-0f96-5d4b-b1f8-a7a56a7de1b0
-- title:
--   P2 M Global Theory Fock Tensor proj casimir  783efc7ae5a1: P2 M Global Theory Fock Tensor proj casimir  783efc7ae5a1
-- statement:
--   The P2 M Global Theory Fock Tensor proj casimir  783efc7ae5a1 construction uses the P2 M Global Theory Fock Tensor proj casimir  783efc7ae5a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockSpaceContainsDiscreteSeriesTensor.lean#L131-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockSpaceContainsDiscreteSeriesTensor.lean#L131-L149

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_75.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionPowAnalyticVectorNormLeStatement
import Definitions.hex_c4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembersStatement
import Definitions.hex_6c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorOfIntegrableDiscreteSeriesCoefficientStatement
import Definitions.hex_a4.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHarishChandraDiscreteSeriesStatement
import Definitions.hex_4b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeightsStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_c2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesIntegrableCoefficientProjectorStatement
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockModelDualPairCasimirApplyStatement
import Definitions.hex_e5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypesJointHarmonicShapeStatement
import Definitions.hex_2e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasimirNumberIdentityDualPairStatement
import Definitions.hex_a9.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbedsOfLowestTypeStatement
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_69.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedActionsAdjointCasimirSymmetricStatement
import Definitions.hex_e2.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryQuotientStatement
import Definitions.hex_de.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormProportionalOfIrreducibleStatement
import Definitions.hex_1c.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DenseRangeFiniteVectorsDiscreteSeriesStatement
import Definitions.hex_bf.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsometryIntertwinerOfDerivedActionStatement
import Definitions.hex_d0.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTensorEmbeddingStatement
import Definitions.hex_b4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSpaceContainsDiscreteSeriesTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockTensor
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible MeasureTheory
variable {p q r s : ℕ} {T0 : GrpData (p * r + q * s) (p * s + q * r)} {T1 : GrpData p q}
  {T2 : GrpData r s}

theorem P2M_GlobalTheory_FockTensor_proj_casimir__783efc7ae5a1 (F : FockData T0 T1 T2) (hF : Continuous F.emb) (D : DSRep T1) (v : D.HK.V)
    (χ : ℚ) (hχ : casimir D.HK.act v = (χ : ℂ) • v) (P : F.H →L[ℂ] F.H)
    (hsa : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y))
    (hio : ∀ z, ∃ io : D.U.H →L[ℂ] F.H, IsHomG D (fockU₁ F hF) io ∧ io (D.ι v) = P z)
    (Q : Pol p q r s) : P (F.ι (casimir (fockAct1 p q r s) Q)) = (χ : ℂ) • P (F.ι Q) := by sorry

alias «GlobalTheory».«FockTensor».«proj_casimir₁» := P2M_GlobalTheory_FockTensor_proj_casimir__783efc7ae5a1

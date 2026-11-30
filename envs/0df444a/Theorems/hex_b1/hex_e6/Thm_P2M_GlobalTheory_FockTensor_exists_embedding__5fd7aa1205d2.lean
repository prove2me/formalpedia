-- Prove2me | Theorems.hex_b1.hex_e6.Thm_P2M_GlobalTheory_FockTensor_exists_embedding__5fd7aa1205d2
-- name    : P2M_GlobalTheory_FockTensor_exists_embedding__5fd7aa1205d2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:12:51.236789+00:00
-- url     : https://prove2.me/theorems/b1e6491c-1b91-4c0f-837d-9594ee50b6fc
-- title:
--   P2 M Global Theory Fock Tensor exists embedding  5fd7aa1205d2: P2 M Global Theory Fock Tensor exists embedding  5fd7aa1205d2
-- statement:
--   The P2 M Global Theory Fock Tensor exists embedding  5fd7aa1205d2 construction uses the P2 M Global Theory Fock Tensor exists embedding  5fd7aa1205d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockSpaceContainsDiscreteSeriesTensor.lean#L151-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockSpaceContainsDiscreteSeriesTensor.lean#L151-L255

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

theorem P2M_GlobalTheory_FockTensor_exists_embedding__5fd7aa1205d2 (F : FockData T0 T1 T2) (hF : Continuous F.emb) (hrs : 1 ≤ r + s)
    (h7 : admQ7) (h8 : admQ8) (D' : DSRep T2) (lam' : Ix r s → ℚ) (hpar : IsParam lam')
    (hgap : GapGt lam' (((r + s : ℕ) : ℝ) ^ 3))
    (hone : Module.finrank ℂ ↥(hwSub D'.HK.act (blattner lam')) = 1)
    (hcas : ∀ y, casimir D'.HK.act y = (((normSq lam' - rhoSq (r + s) : ℚ)) : ℂ) • y)
    (hirr : IrrGK D'.HK) (P : F.H →L[ℂ] F.H)
    (hcomm : ∀ h x, F.π (1, h) (P x) = P (F.π (1, h) x)) (hPP : ∀ x, P (P x) = P x)
    (Φ : Pol p q r s) (hΦ : Φ ∈ hwSub (fockAct2 p q r s) (blattner lam')) (h0 : P (F.ι Φ) ≠ 0)
    (hcasΦ : P (F.ι (casimir (fockAct2 p q r s) Φ)) =
      (((normSq lam' - rhoSq (r + s) : ℚ)) : ℂ) • P (F.ι Φ)) :
    ∃ j : D'.U.H →ₗᵢ[ℂ] F.H, (∀ h y, j (D'.U.π h y) = F.π (1, h) (j y)) ∧ (∀ y, P (j y) = j y) ∧
      ∃ y, j y = P (F.ι Φ) := by sorry

alias «GlobalTheory».«FockTensor».«exists_embedding₂» := P2M_GlobalTheory_FockTensor_exists_embedding__5fd7aa1205d2

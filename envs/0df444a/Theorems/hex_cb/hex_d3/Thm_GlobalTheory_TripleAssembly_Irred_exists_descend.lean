-- Prove2me | Theorems.hex_cb.hex_d3.Thm_GlobalTheory_TripleAssembly_Irred_exists_descend
-- name    : GlobalTheory.TripleAssembly.Irred.exists_descend
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:59:17.978352+00:00
-- url     : https://prove2.me/theorems/cbd38057-ed3f-55cb-9f57-86ca59956b24
-- title:
--   Irred: exists descend
-- statement:
--   The Irred construction uses the exists descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeesawWeilGlobalFactor.lean#L26-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeesawWeilGlobalFactor.lean#L26-L46

import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_e8.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawFramesWeilEquivalence
import Definitions.hex_74.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilArchimedeanFactorStatement
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilUnramifiedFactorStatement
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsArchimedeanIdentityStatement
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorIrreducibleOfCountableDimensionIrreducibleStatement
import Definitions.hex_e6.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorProductIrreducibleCountableDimenStatement
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RankSchwartzBruhatAdicCompletionPiLeAleph0Statement
import Definitions.hex_b6.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilModelStandardCharacterStatement
import Definitions.hex_bb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOneParamSubgroupTransposeGramLieAt
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
import Definitions.hex_e8.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasArchimedeanCharExponentsConjOfHasInfExp
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartNeZero
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_65.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilGlobalFactor
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TripleAssembly GlobalTheory.TripleAssembly.Irred

theorem GlobalTheory.TripleAssembly.Irred.exists_descend {U P : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup P] [Module ℂ P] (S : Submodule ℂ U)
    (p : U →ₗ[ℂ] P) (hp : S.map p = ⊤) (Rel : U → U → Prop) (hex : ∀ f ∈ S, ∃ g, Rel f g)
    (hlin : ∀ f ∈ S, ∀ f' ∈ S, ∀ g g', Rel f g → Rel f' g' → ∀ a b : ℂ, Rel (a • f + b • f') (a • g + b • g'))
    (hker : ∀ f ∈ S, ∀ g, Rel f g → p f = 0 → p g = 0) :
    ∃ b : Module.End ℂ P, ∀ f ∈ S, ∀ g, Rel f g → p g = b (p f) := by sorry

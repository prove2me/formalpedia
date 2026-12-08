-- Prove2me | Theorems.hex_4b.hex_0d.Thm_GlobalTheory_SeeConjProd_conj_res_oToS
-- name    : GlobalTheory.SeeConjProd.conj_res_oToS
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T00:38:24.182482+00:00
-- url     : https://prove2.me/theorems/4b0dd778-daf8-505e-bd06-f374a3983429
-- title:
--   See Conj Prod: conj res o To S
-- statement:
--   The See Conj Prod construction uses the conj res o To S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjInstanceCharacterEqProdResidueFieldAddChars.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjInstanceCharacterEqProdResidueFieldAddChars.lean#L38-L41

import Mathlib
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c2.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CPAsIdeal
import Definitions.hex_c2.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChiSRfl
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_e3.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralAdeleCongrZeroOfResiduesSquarefreeStatement
import Definitions.hex_4b.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TypePrimesProductNotMemSqPlaceStatement
import Definitions.hex_3c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralAdelePrescribedResiduesAndConjStatement
import Definitions.hex_19.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFiniteAdditiveCharNeOneAtEachPrimeStatement
import Definitions.hex_80.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResidueSupportSinglePlaceToConjugatePairSlotStatement
import Definitions.hex_30.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharacterResidueFieldsEqProdGenericShiftStatement
import Definitions.hex_57.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjInstanceCharacterEqProdResidueFieldAddChars
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
noncomputable section
open GlobalTheory GlobalTheory.SeeConjProd
open Formalism.L2.SG.InstExistsPf GlobalTheory.FlagBasis Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable {D : D7}

theorem GlobalTheory.SeeConjProd.conj_res_oToS (PP : Pl D.host.E) (a : 𝓞 D.host.E) :
    GlobalTheory.SeeConjChar.conjRes PP (resS D.host.F PP (sigInt (instOf D) (oToS D.host.F D.host.E a))) =
      Ideal.Quotient.mk (GlobalTheory.IdemSupport.cP PP).asIdeal a := by sorry

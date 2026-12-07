-- Prove2me | Theorems.hex_b7.hex_3d.Thm_GlobalTheory_SplitChoose_isUnit_two_of_not_mem
-- name    : GlobalTheory.SplitChoose.isUnit_two_of_not_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:01:13.233393+00:00
-- url     : https://prove2.me/theorems/b73d3e2f-6d6b-5586-a651-670630c2a607
-- title:
--   Split Choose: is Unit two of not mem
-- statement:
--   The Split Choose construction uses the is Unit two of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsAdmissibleUnipotentSplitPlace.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsAdmissibleUnipotentSplitPlace.lean#L16-L20

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockOfMatrix
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_5f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDualPairIsUnitDetBlocksStatement
import Definitions.hex_81.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalDictionarySplitPlaceStatement
import Definitions.hex_51.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceBigCellExistsAdmissibleInverseStatement
import Definitions.hex_e3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAdmissibleUnipotentSplitPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitChoose

theorem GlobalTheory.SplitChoose.isUnit_two_of_not_mem : ∀ {F : Type} [Field F] [NumberField F] (v : Pl F), (2 : 𝓞 F) ∉ v.asIdeal →
    IsUnit (2 : v.adicCompletionIntegers F) := by sorry

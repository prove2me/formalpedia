-- Prove2me | Theorems.hex_5e.hex_f3.Thm_GlobalTheory_MemN_exists_nStage_tameChi
-- name    : GlobalTheory.MemN.exists_nStage_tameChi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:03:52.00342+00:00
-- url     : https://prove2.me/theorems/5ef35df4-3cd8-5a49-bb60-b5d0d82bb017
-- title:
--   Mem N: exists n Stage tame Chi
-- statement:
--   The Mem N construction uses the exists n Stage tame Chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUnitsOrderOfEq.lean#L29-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUnitsOrderOfEq.lean#L29-L74

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
import Definitions.hex_10.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalStageNonemptyStatement
import Definitions.hex_6b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedDataCharacterStatement
import Definitions.hex_9d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistEmptyLocalStatement
import Definitions.hex_b6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAutomorphicUnipotentLabelsStatement
import Definitions.hex_88.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeNonemptyStatement
import Definitions.hex_49.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentThetaDataStatement
import Definitions.hex_77.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficientsStatement
import Definitions.hex_3c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitsOrderOfEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Df
attribute [local instance] GlobalTheory.Mem.Col2.starE
open GlobalTheory GlobalTheory.MemN
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial

theorem GlobalTheory.MemN.exists_nStage_tameChi :
    ∀ (B : Base) (C : Cols B) (W : RowsRest B C), StandIn W → ∃ N : NStage B C W, IsEmpty N.nd.Loc ∧
      ∀ (k : Fin 2) (v : N.nd.PlG k), ∃ w : (ZMod (B.host.g k))ˣ, orderOf w = B.host.g k - 1 ∧
        ∀ j : Fin B.R.m, N.nd.chiT k v j = w ^ (2 * (j.1 + 1)) := by sorry

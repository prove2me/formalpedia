-- Prove2me | Theorems.hex_5a.hex_e0.Thm_GlobalTheory_MemN_nonempty_nStage_provisional
-- name    : GlobalTheory.MemN.nonempty_nStage_provisional
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:35:11.748795+00:00
-- url     : https://prove2.me/theorems/5ae0837f-f733-5884-b821-e0f8e91869b5
-- title:
--   Mem N: nonempty n Stage provisional
-- statement:
--   The Mem N construction uses the nonempty n Stage provisional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyNStageProvisional.lean#L15-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyNStageProvisional.lean#L15-L51

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_10.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalStageNonemptyStatement
import Definitions.hex_6b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedDataCharacterStatement
import Definitions.hex_9d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistEmptyLocalStatement
import Definitions.hex_b6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAutomorphicUnipotentLabelsStatement
import Definitions.hex_88.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeNonemptyStatement
import Definitions.hex_49.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentThetaDataStatement
import Definitions.hex_77.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficientsStatement
import Definitions.hex_8b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyNStageProvisional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.MemN

theorem GlobalTheory.MemN.nonempty_nStage_provisional :
    ∀ (B : Base) (C : Cols B) (W : RowsRest B C) (χ : Chi B.toPre), ShaOK B.toPre W.shaLen →
      (∀ j w, 1 ≤ j → j ≤ B.R.m → W.etaJ j w = 0) →
      (GoodChi B.toPre χ ∨ ((∀ μ, W.eOp μ = 0) ∧ ∀ μ j, W.eMt μ j = 0)) → Nonempty (NStage B C W) := by sorry

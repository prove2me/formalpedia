-- Prove2me | Theorems.hex_cc.hex_0c.Thm_GlobalTheory_IndJacBlock_modExp_three_two
-- name    : GlobalTheory.IndJacBlock.modExp_three_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:44:43.008513+00:00
-- url     : https://prove2.me/theorems/cc0c346a-0a88-5b6b-8526-61804383be5c
-- title:
--   Ind Jac Block: mod Exp three two
-- statement:
--   The Ind Jac Block construction uses the mod Exp three two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetPairInducedFiltration.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetPairInducedFiltration.lean#L52-L54

import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_37.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeMatrixCharacterLeviBlockExists
import Definitions.hex_4f.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_LeviEmbMemNormalizerLower
import Definitions.hex_c3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetPairInducedFiltration
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.IndJacBlock GlobalTheory.LeviBlockExponentLocal
open GlobalTheory GlobalTheory.IndJacBlock
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IndJacBlock.modExp_three_two (m : Fin 3 → Type) [∀ a, Fintype (m a)] :
    modExp m 2 = -((Fintype.card (m 0) : ℤ) + Fintype.card (m 1)) := by sorry

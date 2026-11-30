-- Prove2me | Theorems.hex_cb.hex_e9.Thm_P2M_GlobalTheory_Glue_NrmT_eOm_add__38788ec0f4b8
-- name    : P2M_GlobalTheory_Glue_NrmT_eOm_add__38788ec0f4b8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T17:24:26.697777+00:00
-- url     : https://prove2.me/theorems/cbe95854-4cdf-52f1-898e-1b4d2c101764
-- title:
--   P2 M Global Theory Glue Nrm T e Om add  38788ec0f4b8: P2 M Global Theory Glue Nrm T e Om add  38788ec0f4b8
-- statement:
--   The P2 M Global Theory Glue Nrm T e Om add  38788ec0f4b8 construction uses the P2 M Global Theory Glue Nrm T e Om add  38788ec0f4b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLogDerivQExpansionModPrimePowSlashTPow.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLogDerivQExpansionModPrimePowSlashTPow.lean#L18-L21

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_e4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponents
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLogDerivQExpansionModPrimePowOfTranslationStatement
import Definitions.hex_ff.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionFinsetProdZpowStatement
import Definitions.hex_1c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowUniqueStatement
import Definitions.hex_f8.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowSlashTPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.NrmT
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ}

theorem P2M_GlobalTheory_Glue_NrmT_eOm_add__38788ec0f4b8 (x y : ℚ) : eOm ε (x + y) = eOm ε x * eOm ε y := by sorry

alias «GlobalTheory».«Glue».«NrmT».«eOm_add'» := P2M_GlobalTheory_Glue_NrmT_eOm_add__38788ec0f4b8

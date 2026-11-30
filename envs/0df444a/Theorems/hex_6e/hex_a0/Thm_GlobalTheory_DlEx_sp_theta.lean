-- Prove2me | Theorems.hex_6e.hex_a0.Thm_GlobalTheory_DlEx_sp_theta
-- name    : GlobalTheory.DlEx.sp_theta
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T17:11:56.809752+00:00
-- url     : https://prove2.me/theorems/6ea09875-25e6-5a4e-8dd8-78605f200357
-- title:
--   Dl Ex: sp theta
-- statement:
--   The Dl Ex construction uses the sp theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLogDerivQExpansionModPrimePowOfTranslation.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLogDerivQExpansionModPrimePowOfTranslation.lean#L42-L44

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_55.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveExpansionQuotientLevelOneStatement
import Definitions.hex_c0.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePowStatement
import Definitions.hex_9d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulOfIsPrimitiveIntegralHahnGaussStatement
import Definitions.hex_24.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponentsStatement
import Definitions.hex_ec.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLogDerivQExpansionModPrimePowOfTranslation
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
open GlobalTheory GlobalTheory.DlEx
variable {Ω : Type} [Field Ω]
variable [Algebra ℚ Ω]

theorem GlobalTheory.DlEx.sp_theta {L : ℕ} (s : ℚ) {x : HahnSeries ℚ Ω} (hx : Sp L x) : Sp L (theta s x) := by sorry

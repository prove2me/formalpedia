-- Prove2me | Theorems.hex_cb.hex_d2.Thm_GlobalTheory_LatAlgebraic_card_eq_finrank
-- name    : GlobalTheory.LatAlgebraic.card_eq_finrank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:34:09.505703+00:00
-- url     : https://prove2.me/theorems/cbd2b0c5-709e-58fa-8040-596c737ee88a
-- title:
--   Lat Algebraic: card eq finrank
-- statement:
--   The Lat Algebraic construction uses the card eq finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmPeriodConstantEqOfCardCmType.lean#L48-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmPeriodConstantEqOfCardCmType.lean#L48-L81

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_db.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodConstantEqOfCardCmType
import Theorems.hex_f0.hex_0c.Thm_GlobalTheory_CMType_card_eq_finrank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory GlobalTheory.LatAlgebraic

theorem GlobalTheory.LatAlgebraic.card_eq_finrank {E : Type} [Field E] [NumberField E] [IsCMField E] {I : Type} [Fintype I]
    {φ : I → E →+* ℂ} (h : IsCMType φ) : Fintype.card I = Module.finrank ℚ (maximalRealSubfield E) := by sorry

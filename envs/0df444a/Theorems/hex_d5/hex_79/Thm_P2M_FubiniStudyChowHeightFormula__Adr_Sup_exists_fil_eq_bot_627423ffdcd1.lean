-- Prove2me | Theorems.hex_d5.hex_79.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Sup_exists_fil_eq_bot_627423ffdcd1
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_Sup_exists_fil_eq_bot_627423ffdcd1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:05:07.94353+00:00
-- url     : https://prove2.me/theorems/d57964ac-51f7-5987-9a63-3cf0d82a073b
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Sup exists fil eq bot 627423ffdcd1: P2 M Fubini Study Chow Height Formula  Adr Sup exists fil eq bot 627423ffdcd1
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Sup exists fil eq bot 627423ffdcd1 construction uses the P2 M Fubini Study Chow Height Formula  Adr Sup exists fil eq bot 627423ffdcd1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsFilEqBot.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsFilEqBot.lean#L28-L33

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_27.hex_48.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsFilEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R B C : Type} [CommRing R] [CommRing B] [CommRing C] {I : Ideal R} {J J' : Ideal B} {L : Ideal C}

theorem P2M_FubiniStudyChowHeightFormula__Adr_Sup_exists_fil_eq_bot_627423ffdcd1 {δ : DividedPowers J} (h : IsNilDP δ) : ∃ N, ∀ n, N ≤ n → fil δ n = ⊥ := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«Sup».«exists_fil_eq_bot» := P2M_FubiniStudyChowHeightFormula__Adr_Sup_exists_fil_eq_bot_627423ffdcd1

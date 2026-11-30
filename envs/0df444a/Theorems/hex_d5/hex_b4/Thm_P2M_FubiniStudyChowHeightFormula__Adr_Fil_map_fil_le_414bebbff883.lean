-- Prove2me | Theorems.hex_d5.hex_b4.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Fil_map_fil_le_414bebbff883
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_Fil_map_fil_le_414bebbff883
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:05:02.232472+00:00
-- url     : https://prove2.me/theorems/d5b44eee-f89c-59ed-a17a-fe692da518dd
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Fil map fil le 414bebbff883: P2 M Fubini Study Chow Height Formula  Adr Fil map fil le 414bebbff883
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Fil map fil le 414bebbff883 construction uses the P2 M Fubini Study Chow Height Formula  Adr Fil map fil le 414bebbff883 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/FilIsSubDPIdeal.lean#L69-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/FilIsSubDPIdeal.lean#L69-L83

import Mathlib
import Definitions.hex_a8.hex_ac.Def_Development_WeilBound_LevelCriteria_IsLevOneIff
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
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
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr FubiniStudyChowHeightFormula₂.Adr.Fil
variable {B : Type} [CommRing B]
omit [CommRing B]

theorem P2M_FubiniStudyChowHeightFormula__Adr_Fil_map_fil_le_414bebbff883 {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J) {C : Type} [CommRing C]
    {J' : Ideal C} (δ' : DividedPowers J') (f : B →+* C) (hf : IsDPMorphism δ δ' f) (N : ℕ) :
    (fil δ N).map f ≤ fil δ' N := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«Fil».«map_fil_le» := P2M_FubiniStudyChowHeightFormula__Adr_Fil_map_fil_le_414bebbff883

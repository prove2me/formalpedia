-- Prove2me | Theorems.hex_c7.hex_30.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Fil_exists_lev_cb824b128c2f
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_Fil_exists_lev_cb824b128c2f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:19:30.707516+00:00
-- url     : https://prove2.me/theorems/c7304952-8a6e-5771-9e87-e1343e99fe9f
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Fil exists lev cb824b128c2f: P2 M Fubini Study Chow Height Formula  Adr Fil exists lev cb824b128c2f
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Fil exists lev cb824b128c2f construction uses the P2 M Fubini Study Chow Height Formula  Adr Fil exists lev cb824b128c2f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/FilIsSubDPIdeal.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/FilIsSubDPIdeal.lean#L49-L51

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_Fil_exists_lev_cb824b128c2f {J : Ideal B} {δ : DividedPowers J} (h : IsNilDP δ) : ∃ n, 1 ≤ n ∧ IsLev δ n := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«Fil».«exists_lev» := P2M_FubiniStudyChowHeightFormula__Adr_Fil_exists_lev_cb824b128c2f

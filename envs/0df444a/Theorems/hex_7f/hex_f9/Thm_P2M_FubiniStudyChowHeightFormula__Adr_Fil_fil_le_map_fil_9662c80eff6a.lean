-- Prove2me | Theorems.hex_7f.hex_f9.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Fil_fil_le_map_fil_9662c80eff6a
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_Fil_fil_le_map_fil_9662c80eff6a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:05:01.929146+00:00
-- url     : https://prove2.me/theorems/7ff9b89f-ec4f-5af5-ae20-0cef41742c31
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Fil fil le map fil 9662c80eff6a: P2 M Fubini Study Chow Height Formula  Adr Fil fil le map fil 9662c80eff6a
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Fil fil le map fil 9662c80eff6a construction uses the P2 M Fubini Study Chow Height Formula  Adr Fil fil le map fil 9662c80eff6a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/FilIsSubDPIdeal.lean#L87-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/FilIsSubDPIdeal.lean#L87-L139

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_Fil_fil_le_map_fil_9662c80eff6a : ∀ (B : Type) [CommRing B] (J : Ideal B) (δ : DividedPowers J) (C : Type) [CommRing C]
    (J' : Ideal C) (δ' : DividedPowers J') (f : B →+* C), IsDPMorphism δ δ' f → J' = J.map f →
    ∀ N, fil δ' N ≤ (fil δ N).map f := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«Fil».«fil_le_map_fil» := P2M_FubiniStudyChowHeightFormula__Adr_Fil_fil_le_map_fil_9662c80eff6a

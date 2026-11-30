-- Prove2me | Theorems.hex_b8.hex_6d.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Fil_exists_quot_0ebf9d2ca83d
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_Fil_exists_quot_0ebf9d2ca83d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:09:44.83866+00:00
-- url     : https://prove2.me/theorems/b86daf8e-318b-4226-892a-a0cc9b6cfcb5
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Fil exists quot 0ebf9d2ca83d: P2 M Fubini Study Chow Height Formula  Adr Fil exists quot 0ebf9d2ca83d
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Fil exists quot 0ebf9d2ca83d construction uses the P2 M Fubini Study Chow Height Formula  Adr Fil exists quot 0ebf9d2ca83d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/FilIsSubDPIdeal.lean#L53-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/FilIsSubDPIdeal.lean#L53-L65

import Mathlib
import Definitions.hex_a8.hex_ac.Def_Development_WeilBound_LevelCriteria_IsLevOneIff
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_Fil_exists_quot_0ebf9d2ca83d {J : Ideal B} (δ : DividedPowers J) (𝔟 : Ideal B) (h𝔟 : δ.IsSubDPIdeal 𝔟) :
    ∃ δ' : DividedPowers (J.map (Ideal.Quotient.mk 𝔟)), IsDPMorphism δ δ' (Ideal.Quotient.mk 𝔟) ∧
      ∀ (C : Type) [CommRing C] (J'' : Ideal C) (δ'' : DividedPowers J'') (g : B ⧸ 𝔟 →+* C),
        IsDPMorphism δ δ'' (g.comp (Ideal.Quotient.mk 𝔟)) → IsDPMorphism δ' δ'' g := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«Fil».«exists_quot» := P2M_FubiniStudyChowHeightFormula__Adr_Fil_exists_quot_0ebf9d2ca83d

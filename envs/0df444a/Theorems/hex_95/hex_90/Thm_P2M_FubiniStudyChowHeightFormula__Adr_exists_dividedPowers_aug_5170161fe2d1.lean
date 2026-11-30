-- Prove2me | Theorems.hex_95.hex_90.Thm_P2M_FubiniStudyChowHeightFormula__Adr_exists_dividedPowers_aug_5170161fe2d1
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_exists_dividedPowers_aug_5170161fe2d1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:05:08.463592+00:00
-- url     : https://prove2.me/theorems/9590ace4-402a-5352-a6a6-3e37e962cf09
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr exists divided Powers aug 5170161fe2d1: P2 M Fubini Study Chow Height Formula  Adr exists divided Powers aug 5170161fe2d1
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr exists divided Powers aug 5170161fe2d1 construction uses the P2 M Fubini Study Chow Height Formula  Adr exists divided Powers aug 5170161fe2d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsDividedPowersAug.lean#L34-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsDividedPowersAug.lean#L34-L51

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_04.hex_07.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_DpOfPre
import Definitions.hex_b5.hex_5a.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ChooseFac
import Definitions.hex_2f.hex_6f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsDividedPowersAug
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
open PowerSeries

theorem P2M_FubiniStudyChowHeightFormula__Adr_exists_dividedPowers_aug_5170161fe2d1 : ∀ (B : Type) [CommRing B] (Q : PDPoly B),
    ∃ η : DividedPowers Q.aug, ∀ n : ℕ, η.dpow n (Q.e 1) = Q.e n := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«exists_dividedPowers_aug» := P2M_FubiniStudyChowHeightFormula__Adr_exists_dividedPowers_aug_5170161fe2d1

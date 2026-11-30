-- Prove2me | Theorems.hex_97.hex_11.Thm_P2M_FubiniStudyChowHeightFormula__Adr_exists_std_14058e27faad
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_exists_std_14058e27faad
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:05:10.436123+00:00
-- url     : https://prove2.me/theorems/971109a6-94df-50dd-a1b3-88fa1e0ca48d
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr exists std 14058e27faad: P2 M Fubini Study Chow Height Formula  Adr exists std 14058e27faad
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr exists std 14058e27faad construction uses the P2 M Fubini Study Chow Height Formula  Adr exists std 14058e27faad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsDividedPowersAug.lean#L180-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsDividedPowersAug.lean#L180-L187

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_exists_std_14058e27faad (B : Type) [CommRing B] (J : Ideal B) (δ : DividedPowers J) (Q : PDPoly B) :
    ∃ η : DividedPowers (Q.ext J), Q.IsStd δ η := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«exists_std» := P2M_FubiniStudyChowHeightFormula__Adr_exists_std_14058e27faad

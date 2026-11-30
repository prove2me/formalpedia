-- Prove2me | Theorems.hex_b5.hex_98.Thm_P2M_FubiniStudyChowHeightFormula__Adr_num2_168fee215a74
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_num2_168fee215a74
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:07.341726+00:00
-- url     : https://prove2.me/theorems/b5981b8a-1c39-526d-826f-adccec5ae588
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr num2 168fee215a74: P2 M Fubini Study Chow Height Formula  Adr num2 168fee215a74
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr num2 168fee215a74 construction uses the P2 M Fubini Study Chow Height Formula  Adr num2 168fee215a74 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ChooseFac.lean#L53-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ChooseFac.lean#L53-L66

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_ce.hex_50.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_PreOfGens
import Definitions.hex_7e.hex_51.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsLiftAndAug
import Definitions.hex_b5.hex_5a.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ChooseFac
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
variable {B : Type} [CommRing B]

theorem P2M_FubiniStudyChowHeightFormula__Adr_num2_168fee215a74 (n l M : ℕ) {K : ℕ} (hK : K ≠ 0) (hM : M * l.factorial ^ n = (n * l).factorial) :
    M * n.uniformBell K * (n * l + n * K).choose (n * l) = (l + K).choose l ^ n * n.uniformBell (l + K) := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«num2» := P2M_FubiniStudyChowHeightFormula__Adr_num2_168fee215a74

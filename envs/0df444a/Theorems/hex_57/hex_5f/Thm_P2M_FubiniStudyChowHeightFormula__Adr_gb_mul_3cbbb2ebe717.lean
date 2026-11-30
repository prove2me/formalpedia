-- Prove2me | Theorems.hex_57.hex_5f.Thm_P2M_FubiniStudyChowHeightFormula__Adr_gb_mul_3cbbb2ebe717
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_gb_mul_3cbbb2ebe717
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:03.697451+00:00
-- url     : https://prove2.me/theorems/575f060a-ed12-50c7-bbe0-61e7fb041738
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr gb mul 3cbbb2ebe717: P2 M Fubini Study Chow Height Formula  Adr gb mul 3cbbb2ebe717
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr gb mul 3cbbb2ebe717 construction uses the P2 M Fubini Study Chow Height Formula  Adr gb mul 3cbbb2ebe717 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ChooseFac.lean#L72-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ChooseFac.lean#L72-L85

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_gb_mul_3cbbb2ebe717 (Q : PDPoly B) {K : ℕ} (hK : K ≠ 0) (m n : ℕ) :
    gb Q K m * gb Q K n = ((m + n).choose m : Q.P) * gb Q K (m + n) := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«gb_mul» := P2M_FubiniStudyChowHeightFormula__Adr_gb_mul_3cbbb2ebe717

-- Prove2me | Theorems.hex_5d.hex_3b.Thm_P2M_FubiniStudyChowHeightFormula__Adr_e_pow_7fe9ebe18ab7
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_e_pow_7fe9ebe18ab7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:05:10.561569+00:00
-- url     : https://prove2.me/theorems/5d3b4d8d-042f-5698-a95f-00334cb77f65
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr e pow 7fe9ebe18ab7: P2 M Fubini Study Chow Height Formula  Adr e pow 7fe9ebe18ab7
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr e pow 7fe9ebe18ab7 construction uses the P2 M Fubini Study Chow Height Formula  Adr e pow 7fe9ebe18ab7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ChooseFac.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ChooseFac.lean#L18-L28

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_e_pow_7fe9ebe18ab7 (Q : PDPoly B) (l n : ℕ) :
    ∃ M : ℕ, M * l.factorial ^ n = (n * l).factorial ∧ Q.e l ^ n = (M : Q.P) * Q.e (n * l) := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«e_pow» := P2M_FubiniStudyChowHeightFormula__Adr_e_pow_7fe9ebe18ab7

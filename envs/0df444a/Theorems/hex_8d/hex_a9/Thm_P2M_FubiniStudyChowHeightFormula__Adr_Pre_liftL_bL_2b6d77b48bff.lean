-- Prove2me | Theorems.hex_8d.hex_a9.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Pre_liftL_bL_2b6d77b48bff
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_Pre_liftL_bL_2b6d77b48bff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:04:06.313526+00:00
-- url     : https://prove2.me/theorems/8da96c27-2bb7-51f7-90bb-234a8477c94b
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Pre lift L b L 2b6d77b48bff: P2 M Fubini Study Chow Height Formula  Adr Pre lift L b L 2b6d77b48bff
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Pre lift L b L 2b6d77b48bff construction uses the P2 M Fubini Study Chow Height Formula  Adr Pre lift L b L 2b6d77b48bff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/CompAdd.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/CompAdd.lean#L30-L31

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_a8.hex_ac.Def_Development_WeilBound_LevelCriteria_IsLevOneIff
import Definitions.hex_19.hex_94.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_CompAdd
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
open FubiniStudyChowHeightFormula₂.Adr.Pre
open GlobalTheory.PDA.Model TensorProduct
variable {B : Type} [CommRing B]

theorem P2M_FubiniStudyChowHeightFormula__Adr_Pre_liftL_bL_2b6d77b48bff (c : ℕ → B) (h0 : c 0 = 1) (hm : ∀ m n, c m * c n = ((m + n).choose m : B) * c (m + n))
    (n : ℕ) : liftL c h0 hm (bL n) = c n := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«Pre».«liftL_bL» := P2M_FubiniStudyChowHeightFormula__Adr_Pre_liftL_bL_2b6d77b48bff

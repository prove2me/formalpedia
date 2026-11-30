-- Prove2me | Theorems.hex_b7.hex_fc.Thm_P2M_FubiniStudyChowHeightFormula__Adr_liftAlg_e_cba27e8780e7
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_liftAlg_e_cba27e8780e7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:08.341041+00:00
-- url     : https://prove2.me/theorems/b7fced7b-4a65-5bd4-907a-00897a0d71fc
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr lift Alg e cba27e8780e7: P2 M Fubini Study Chow Height Formula  Adr lift Alg e cba27e8780e7
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr lift Alg e cba27e8780e7 construction uses the P2 M Fubini Study Chow Height Formula  Adr lift Alg e cba27e8780e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsLiftAndAug.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsLiftAndAug.lean#L28-L31

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_7e.hex_51.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsLiftAndAug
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
variable {B : Type} [CommRing B]

theorem P2M_FubiniStudyChowHeightFormula__Adr_liftAlg_e_cba27e8780e7 (Q : PDPoly B) {C : Type} [CommRing C] [Algebra B C] (c : ℕ → C) (h0 : c 0 = 1)
    (hm : ∀ m n, c m * c n = ((m + n).choose m : C) * c (m + n)) (n : ℕ) :
    liftAlg Q c h0 hm (Q.e n) = c n := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«liftAlg_e» := P2M_FubiniStudyChowHeightFormula__Adr_liftAlg_e_cba27e8780e7

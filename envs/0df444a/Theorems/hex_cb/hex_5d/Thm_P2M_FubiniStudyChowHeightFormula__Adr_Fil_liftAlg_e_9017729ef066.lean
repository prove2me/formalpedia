-- Prove2me | Theorems.hex_cb.hex_5d.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Fil_liftAlg_e_9017729ef066
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_Fil_liftAlg_e_9017729ef066
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:05:01.169767+00:00
-- url     : https://prove2.me/theorems/cb5d9301-ad09-5e62-b787-1c4e82f99ed7
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Fil lift Alg e 9017729ef066: P2 M Fubini Study Chow Height Formula  Adr Fil lift Alg e 9017729ef066
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Fil lift Alg e 9017729ef066 construction uses the P2 M Fubini Study Chow Height Formula  Adr Fil lift Alg e 9017729ef066 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/FilIsSubDPIdeal.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/FilIsSubDPIdeal.lean#L27-L30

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_Fil_liftAlg_e_9017729ef066 (Q : PDPoly B) {C : Type} [CommRing C] [Algebra B C] (c : ℕ → C) (h0 : c 0 = 1)
    (hm : ∀ m n, c m * c n = ((m + n).choose m : C) * c (m + n)) (n : ℕ) :
    liftAlg Q c h0 hm (Q.e n) = c n := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«Fil».«liftAlg_e» := P2M_FubiniStudyChowHeightFormula__Adr_Fil_liftAlg_e_9017729ef066

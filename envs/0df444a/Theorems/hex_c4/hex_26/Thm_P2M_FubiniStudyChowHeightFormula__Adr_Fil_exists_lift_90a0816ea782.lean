-- Prove2me | Theorems.hex_c4.hex_26.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Fil_exists_lift_90a0816ea782
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_Fil_exists_lift_90a0816ea782
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:04:01.785507+00:00
-- url     : https://prove2.me/theorems/c4264300-97e3-5859-aa55-16a59ed131f5
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Fil exists lift 90a0816ea782: P2 M Fubini Study Chow Height Formula  Adr Fil exists lift 90a0816ea782
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Fil exists lift 90a0816ea782 construction uses the P2 M Fubini Study Chow Height Formula  Adr Fil exists lift 90a0816ea782 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/FilIsSubDPIdeal.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/FilIsSubDPIdeal.lean#L32-L36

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_Fil_exists_lift_90a0816ea782 (Q : PDPoly B) (C : Type) [CommRing C] (f : B →+* C) (c : ℕ → C) (h0 : c 0 = 1)
    (hm : ∀ m n, c m * c n = ((m + n).choose m : C) * c (m + n)) :
    ∃ F : Q.P →+* C, (∀ b, F (algebraMap B Q.P b) = f b) ∧ ∀ n, F (Q.e n) = c n := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«Fil».«exists_lift» := P2M_FubiniStudyChowHeightFormula__Adr_Fil_exists_lift_90a0816ea782

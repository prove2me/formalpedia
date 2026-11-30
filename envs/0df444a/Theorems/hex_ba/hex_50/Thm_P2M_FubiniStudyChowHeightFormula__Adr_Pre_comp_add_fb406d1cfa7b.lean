-- Prove2me | Theorems.hex_ba.hex_50.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Pre_comp_add_fb406d1cfa7b
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_Pre_comp_add_fb406d1cfa7b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:04:05.336471+00:00
-- url     : https://prove2.me/theorems/ba5008e3-80bf-5e19-a917-a68707902350
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Pre comp add fb406d1cfa7b: P2 M Fubini Study Chow Height Formula  Adr Pre comp add fb406d1cfa7b
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Pre comp add fb406d1cfa7b construction uses the P2 M Fubini Study Chow Height Formula  Adr Pre comp add fb406d1cfa7b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/CompAdd.lean#L68-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/CompAdd.lean#L68-L119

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_Pre_comp_add_fb406d1cfa7b {J : Ideal B} {γ : ℕ → B → B} (H : IsPreDP J γ) {a b : B} (ha : a ∈ J) (hb : b ∈ J)
    (ka : ∀ m n : ℕ, n ≠ 0 → γ m (γ n a) = (m.uniformBell n : B) * γ (m * n) a)
    (kb : ∀ m n : ℕ, n ≠ 0 → γ m (γ n b) = (m.uniformBell n : B) * γ (m * n) b) (m n : ℕ) (hn : n ≠ 0) :
    γ m (γ n (a + b)) = (m.uniformBell n : B) * γ (m * n) (a + b) := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«Pre».«comp_add» := P2M_FubiniStudyChowHeightFormula__Adr_Pre_comp_add_fb406d1cfa7b

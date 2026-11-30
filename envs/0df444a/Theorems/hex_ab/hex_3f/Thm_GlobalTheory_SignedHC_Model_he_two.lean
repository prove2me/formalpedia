-- Prove2me | Theorems.hex_ab.hex_3f.Thm_GlobalTheory_SignedHC_Model_he_two
-- name    : GlobalTheory.SignedHC.Model.he_two
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:58:38.986912+00:00
-- url     : https://prove2.me/theorems/ab3ffd1b-1523-5e27-820f-587bc1590dc5
-- title:
--   Model: he two
-- statement:
--   The Model construction uses the he two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/UnitarySixTwoHarishChandraParameter.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/UnitarySixTwoHarishChandraParameter.lean#L48-L50

import Mathlib
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_54.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Foundations_UnitarySixTwoHarishChandraParameter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC GlobalTheory.SignedHC.Model

theorem GlobalTheory.SignedHC.Model.he_two : ∀ z ∈ Icc (-6 : ℤ) 6,
    (HeInterlace {(5 / 2, true), (-3 / 2, true)} {((z : ℚ), true)} ↔ -1 ≤ z ∧ z ≤ 2) ∧
    (StrictInterlace {5 / 2, -3 / 2} {(z : ℚ)} ↔ -1 ≤ z ∧ z ≤ 2) := by sorry

-- Prove2me | Theorems.hex_63.hex_fb.Thm_GlobalTheory_Mass_Model_classMass_of_le
-- name    : GlobalTheory.Mass.Model.classMass_of_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:20:29.443592+00:00
-- url     : https://prove2.me/theorems/63fb67e7-e127-52f7-9459-5a44923ab4b5
-- title:
--   Model: class Mass of le
-- statement:
--   The Model construction uses the class Mass of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassBotBotOfInfinite.lean#L70-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassBotBotOfInfinite.lean#L70-L127

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_c2.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassBotBotOfInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Model
variable {G : Type} [Group G] {Γ K K' : Subgroup G}

theorem GlobalTheory.Mass.Model.classMass_of_le (h : FiniteClasses Γ K) (hle : K' ≤ K) (hi : K'.relIndex K ≠ 0) :
    classMass Γ K' = K'.relIndex K * classMass Γ K := by sorry

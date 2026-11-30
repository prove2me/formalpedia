-- Prove2me | Theorems.hex_6d.hex_15.Thm_GlobalTheory_Mass_Model_classMass_bot_bot_of_infinite
-- name    : GlobalTheory.Mass.Model.classMass_bot_bot_of_infinite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:50:54.265365+00:00
-- url     : https://prove2.me/theorems/6d15d32d-833e-52ae-99fb-62652693f99c
-- title:
--   Model: class Mass bot bot of infinite
-- statement:
--   The Model construction uses the class Mass bot bot of infinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassBotBotOfInfinite.lean#L152-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassBotBotOfInfinite.lean#L152-L166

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

theorem GlobalTheory.Mass.Model.classMass_bot_bot_of_infinite [Infinite G] : classMass (⊥ : Subgroup G) ⊥ = 0 := by sorry

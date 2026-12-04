-- Prove2me | Theorems.hex_9f.hex_80.Thm_GlobalTheory_Fc_LgModel_largeBaseProperty_of_isAlgebraic
-- name    : GlobalTheory.Fc.LgModel.largeBaseProperty_of_isAlgebraic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:18:19.773875+00:00
-- url     : https://prove2.me/theorems/9f8002e7-22ac-526c-9dc6-55ce0e0cbc5b
-- title:
--   Lg Model: large Base Property of is Algebraic
-- statement:
--   The Lg Model construction uses the large Base Property of is Algebraic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/NotLargeBaseConditionDisjoint.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/NotLargeBaseConditionDisjoint.lean#L21-L26

import Mathlib
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotBaseCondFalse
import Definitions.hex_7a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotLargeBaseConditionDisjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.LgModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField
variable {KP : ∀ B : Base, Fr B.toPre → Prop} {Q Q' R : V4.Slot} {Bd : BdT} {Lk : LkT Bd}

theorem GlobalTheory.Fc.LgModel.largeBaseProperty_of_isAlgebraic (S₁ S₂ : Ctx → Finset ℂ) (P : Ctx → Finset ℕ) (A : Ctx → ℕ → Finset ℕ)
    (h₁ : ∀ K, ∀ z ∈ S₁ K, IsAlgebraic ℚ z) (h₂ : ∀ K, ∀ z ∈ S₂ K, IsAlgebraic ℚ z) :
    LargeBaseCondition KP Q fun K X _ T _ => Has₂ X.B (S₁ K) (S₂ K) ∧ P K ⊆ T.pl ∧ T.Avoids (A K) := by sorry

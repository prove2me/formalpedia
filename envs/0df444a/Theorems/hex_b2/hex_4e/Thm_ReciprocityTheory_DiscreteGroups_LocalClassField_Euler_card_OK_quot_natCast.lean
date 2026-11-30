-- Prove2me | Theorems.hex_b2.hex_4e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Euler_card_OK_quot_natCast
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.Euler.card_OK_quot_natCast
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:30:43.917489+00:00
-- url     : https://prove2.me/theorems/b24e76c7-552b-5b10-8a73-e2f8c2f4375b
-- title:
--   Euler: card OK quot nat Cast
-- statement:
--   The Euler construction uses the card OK quot nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/EulerLatticeA.lean#L47-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/EulerLatticeA.lean#L47-L57

import Definitions.hex_16.hex_14.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EulerDefs
import Definitions.hex_a2.hex_1d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EulerLatticeA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField ReciprocityTheory.DiscreteGroups.LocalClassField.Euler
open _root_.Neutral.B1 Function
noncomputable section
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
attribute [local instance] zpAlgOK

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.Euler.card_OK_quot_natCast (hK : FiniteDimensional ℚ_[p] K) {n : ℕ} (hn : n ≠ 0) :
    Nat.card (OK p K ⧸ Ideal.span {(n : OK p K)}) = (p ^ padicValNat p n) ^ Module.finrank ℚ_[p] K := by sorry

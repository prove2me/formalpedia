-- Prove2me | Theorems.hex_8d.hex_30.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_valueGroup_eq_zmultiples_of_pos
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.valueGroup_eq_zmultiples_of_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:01:42.4188+00:00
-- url     : https://prove2.me/theorems/8d309c90-1022-4e6f-bba5-934b719d188d
-- title:
--   Local Class Field: value Group eq zmultiples of pos
-- statement:
--   The Local Class Field construction uses the value Group eq zmultiples of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/ValUnitsB.lean#L92-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/ValUnitsB.lean#L92-L94

import Definitions.hex_a4.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsA
import Definitions.hex_a9.hex_2b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh
noncomputable section
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.valueGroup_eq_zmultiples_of_pos (he : 0 < eK p K) :
    valueGroup p K = AddSubgroup.zmultiples ((eK p K : ℝ)⁻¹) := by sorry

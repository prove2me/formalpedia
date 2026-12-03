-- Prove2me | Theorems.hex_db.hex_4d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vK_surjective
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.vK_surjective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:01:08.780814+00:00
-- url     : https://prove2.me/theorems/db4d1fcd-5f87-4efc-bacb-787f8bd5573b
-- title:
--   Local Class Field: v K surjective
-- statement:
--   The Local Class Field construction uses the v K surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/ValUnitsB.lean#L160-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/ValUnitsB.lean#L160-L161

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

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.vK_surjective (hK : FiniteDimensional ℚ_[p] K) : Function.Surjective (vK p K) := by sorry

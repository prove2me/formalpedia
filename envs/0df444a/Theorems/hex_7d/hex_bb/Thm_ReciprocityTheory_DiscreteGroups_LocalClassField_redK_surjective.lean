-- Prove2me | Theorems.hex_7d.hex_bb.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_redK_surjective
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.redK_surjective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:06:04.532365+00:00
-- url     : https://prove2.me/theorems/7dbbf00e-be11-53f9-b3e8-e0a26f43ee41
-- title:
--   Local Class Field: red K surjective
-- statement:
--   The Local Class Field construction uses the red K surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/ValUnitsG.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/ValUnitsG.lean#L21-L24

import Definitions.hex_95.hex_d3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsF
import Definitions.hex_1e.hex_90.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsG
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
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.redK_surjective : Function.Surjective (redK p K) := by sorry

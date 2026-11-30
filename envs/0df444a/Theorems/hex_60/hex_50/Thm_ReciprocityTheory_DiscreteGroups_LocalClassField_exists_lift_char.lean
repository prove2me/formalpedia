-- Prove2me | Theorems.hex_60.hex_50.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_lift_char
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.exists_lift_char
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:18:17.017608+00:00
-- url     : https://prove2.me/theorems/60501631-9318-5085-a109-f572c8ccf2a2
-- title:
--   Local Class Field: exists lift char
-- statement:
--   The Local Class Field construction uses the exists lift char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecPair.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecPair.lean#L13-L17

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.exists_lift_char (χ : charGrp (GK p K)) : ∃ t : GK p K → ℚ, IsLocallyConstant t ∧
    ∀ g, (QuotientAddGroup.mk (t g) : QZ) = χ.1 (Additive.ofMul g) := by sorry

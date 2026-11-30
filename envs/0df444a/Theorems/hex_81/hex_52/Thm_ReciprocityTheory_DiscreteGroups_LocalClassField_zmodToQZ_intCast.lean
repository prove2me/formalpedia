-- Prove2me | Theorems.hex_81.hex_52.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_zmodToQZ_intCast
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.zmodToQZ_intCast
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:08:03.504422+00:00
-- url     : https://prove2.me/theorems/81524f65-7ee0-5923-8b08-df9717e36112
-- title:
--   Local Class Field: zmod To QZ int Cast
-- statement:
--   The Local Class Field construction uses the zmod To QZ int Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/ExistenceA.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/ExistenceA.lean#L27-L31

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_11.hex_e4.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Kummer
import Definitions.hex_f2.hex_f6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistenceA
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
variable {p : ℕ} [Fact p.Prime] {K L : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.zmodToQZ_intCast (n : ℕ) [NeZero n] (m : ℤ) :
    zmodToQZ n (m : ZMod n) = QuotientAddGroup.mk ((m : ℚ) / n) := by sorry

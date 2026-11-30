-- Prove2me | Theorems.hex_73.hex_92.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_units_of_cocycle
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.exists_units_of_cocycle
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T11:09:32.294024+00:00
-- url     : https://prove2.me/theorems/73923353-68e7-40b5-a8df-a89ec7ce9f57
-- title:
--   Local Class Field: exists units of cocycle
-- statement:
--   The Local Class Field construction uses the exists units of cocycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RestrictedMultiplicativeH1Subsingleton.lean#L11-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RestrictedMultiplicativeH1Subsingleton.lean#L11-L92

import Mathlib
import Definitions.hex_85.hex_fe.Def_ReciprocityTheory_NeutralLocalFields_Duality
import Definitions.hex_9a.hex_58.Def_ReciprocityTheory_GroupCohomology_InfRes
import Definitions.hex_f4.hex_31.Def_ReciprocityTheory_GroupCohomology_FiveTerm
import Definitions.hex_15.hex_7c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_KbarRepContAction
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RestrictedMultiplicativeH1Subsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.exists_units_of_cocycle {K L : Type*} [Field K] [Field L] [Algebra K L] (H : Subgroup (L ≃ₐ[K] L))
    (f : H → Lˣ) (E : IntermediateField K L) [FiniteDimensional K E]
    (hE : ∀ h : H, (h : L ≃ₐ[K] L) ∈ E.fixingSubgroup → f h = 1)
    (hc : ∀ g h : H, f (g * h) = f g * Units.map ((g : L ≃ₐ[K] L) : L →* L) (f h)) :
    ∃ β : Lˣ, ∀ h : H, f h = Units.map ((h : L ≃ₐ[K] L) : L →* L) β / β := by sorry

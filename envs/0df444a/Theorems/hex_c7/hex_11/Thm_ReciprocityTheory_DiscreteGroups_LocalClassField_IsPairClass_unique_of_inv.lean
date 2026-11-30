-- Prove2me | Theorems.hex_c7.hex_11.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsPairClass_unique_of_inv
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.IsPairClass.unique_of_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:17:42.557144+00:00
-- url     : https://prove2.me/theorems/c7114d17-2db3-4e72-a215-cfd730a866e4
-- title:
--   Is Pair Class: unique of inv
-- statement:
--   The Is Pair Class construction uses the unique of inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecPair.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecPair.lean#L26-L30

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

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.IsPairClass.unique_of_inv {a : (kbarT p K).V} (ha : ∀ g, (kbarT p K).rho g a = a) {χ : charGrp (GK p K)}
    {c c' : Br p K} (h : IsPairClass p K a χ c) (h' : IsPairClass p K a χ c') : c = c' := by sorry

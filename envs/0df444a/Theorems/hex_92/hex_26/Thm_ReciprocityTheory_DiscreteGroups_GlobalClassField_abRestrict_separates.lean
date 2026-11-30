-- Prove2me | Theorems.hex_92.hex_26.Thm_ReciprocityTheory_DiscreteGroups_GlobalClassField_abRestrict_separates
-- name    : ReciprocityTheory.DiscreteGroups.GlobalClassField.abRestrict_separates
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:05:06.851851+00:00
-- url     : https://prove2.me/theorems/92263933-9827-48e4-a745-bf10b0eb414b
-- title:
--   Global Class Field: ab Restrict separates
-- statement:
--   The Global Class Field construction uses the ab Restrict separates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/GlobalClassField/AsGabLim.lean#L108-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/GlobalClassField/AsGabLim.lean#L108-L112

import Mathlib
import Definitions.hex_2f.hex_33.Def_ReciprocityTheory_NeutralLocalFields_Reciprocity
import Definitions.hex_7f.hex_26.Def_ReciprocityTheory_ClassFieldTheory_GlobalClassField_AsGabLim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.GlobalClassField
open _root_.Neutral.B1 Topology Function
open scoped commutatorElement
variable {F : Type*} [Field F] {L L' : IntermediateField F (AlgebraicClosure F)}

theorem ReciprocityTheory.DiscreteGroups.GlobalClassField.abRestrict_separates [CharZero F] (x : Field.absoluteGaloisGroupAbelianization F)
    (hx : ∀ (L : IntermediateField F (AlgebraicClosure F)) (h : IsFiniteAbelian F L), abRestrict F L h x = 1) : x = 1 := by sorry

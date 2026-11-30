-- Prove2me | Theorems.hex_a2.hex_a1.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_pullChar_apply
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.pullChar_apply
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:17:51.647743+00:00
-- url     : https://prove2.me/theorems/a2a1a436-96f3-483d-b9f9-beb13fd951b3
-- title:
--   Local Class Field: pull Char apply
-- statement:
--   The Local Class Field construction uses the pull Char apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecAbA.lean#L126-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecAbA.lean#L126-L126

import Mathlib
import Definitions.hex_5f.hex_8a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_QZDefs
import Definitions.hex_96.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecAbA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 Function
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] {A : Type} [AddCommGroup A] (π : Additive G →+ A)
  (hc : IsLocallyConstant fun g : G => π (Additive.ofMul g))

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.pullChar_apply (ψ : A →+ QZ) (g : G) : (pullChar π hc ψ).1 (Additive.ofMul g) = ψ (π (Additive.ofMul g)) := by sorry

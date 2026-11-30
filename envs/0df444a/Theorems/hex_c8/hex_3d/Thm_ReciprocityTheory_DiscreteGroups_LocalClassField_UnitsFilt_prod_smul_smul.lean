-- Prove2me | Theorems.hex_c8.hex_3d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_UnitsFilt_prod_smul_smul
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.UnitsFilt.prod_smul_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T10:51:41.035228+00:00
-- url     : https://prove2.me/theorems/c83d230c-6db9-4847-aca7-c0041a767438
-- title:
--   Units Filt: prod smul smul
-- statement:
--   The Units Filt construction uses the prod smul smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/UnitsHerbrandB.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/UnitsHerbrandB.lean#L26-L28

import Mathlib
import Definitions.hex_02.hex_9d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsHerbrandA
import Definitions.hex_88.hex_08.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsHerbrandB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField ReciprocityTheory.DiscreteGroups.LocalClassField.UnitsFilt
open Finset
variable {R : Type*} [Field R] {G : Type*} [Group G] [Fintype G] [MulSemiringAction G R]

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.UnitsFilt.prod_smul_smul (g : G) (x : R) : ∏ g' : G, g' • g • x = ∏ g' : G, g' • x := by sorry

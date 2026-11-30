-- Prove2me | Theorems.hex_ad.hex_11.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_UnitsFilt_normU_val
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.UnitsFilt.normU_val
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:08:32.70069+00:00
-- url     : https://prove2.me/theorems/ad111ec3-d560-4e79-846d-e9a9edabac49
-- title:
--   Units Filt: norm U val
-- statement:
--   The Units Filt construction uses the norm U val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/UnitsHerbrandB.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/UnitsHerbrandB.lean#L18-L19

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

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.UnitsFilt.normU_val (u : Rˣ) : ((normU G u : Rˣ) : R) = ∏ g : G, g • (u : R) := by sorry

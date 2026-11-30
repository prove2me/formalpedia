-- Prove2me | Theorems.hex_b7.hex_5e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_UnitsFilt_sum_pow_eq
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.UnitsFilt.sum_pow_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T10:52:15.20441+00:00
-- url     : https://prove2.me/theorems/b75e7c72-81d4-49eb-bcd0-ed670f9317ca
-- title:
--   Units Filt: sum pow eq
-- statement:
--   The Units Filt construction uses the sum pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/UnitsHerbrandB.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/UnitsHerbrandB.lean#L30-L35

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

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.UnitsFilt.sum_pow_eq {g₀ : G} (hg : ∀ g, g ∈ Subgroup.zpowers g₀) (f : G → R) :
    ∑ k ∈ range (orderOf g₀), f (g₀ ^ k) = ∑ g, f g := by sorry

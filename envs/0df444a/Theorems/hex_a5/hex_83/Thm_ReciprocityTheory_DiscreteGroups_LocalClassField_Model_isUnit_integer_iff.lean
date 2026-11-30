-- Prove2me | Theorems.hex_a5.hex_83.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Model_isUnit_integer_iff
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.Model.isUnit_integer_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:15:35.145128+00:00
-- url     : https://prove2.me/theorems/a58346d3-469b-5d6a-a3b9-8cda37d95fb0
-- title:
--   Model: is Unit integer iff
-- statement:
--   The Model construction uses the is Unit integer iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/TransportBA.lean#L89-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/TransportBA.lean#L89-L106

import Mathlib
import Definitions.hex_31.hex_c8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportDefs
import Definitions.hex_1e.hex_90.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsG
import Definitions.hex_48.hex_b5.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_ModelC
import Definitions.hex_cf.hex_3d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ValuativeRel Function ReciprocityTheory.Neutral.Cmp
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] {p : ℕ} [Fact p.Prime] (m : Model K p)

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.Model.isUnit_integer_iff (x : Kˣ) (hx : (x : K) ∈ 𝒪[K]) :
    IsUnit (⟨x, hx⟩ : 𝒪[K]) ↔ vK p m.K' (m.eU x) = 0 := by sorry

-- Prove2me | Theorems.hex_a1.hex_03.Thm_Formalism_MainNotions_G_GLWeightTheory_v2rep_graded
-- name    : Formalism.MainNotions.G.GLWeightTheory.v2rep_graded
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:01:47.334337+00:00
-- url     : https://prove2.me/theorems/a1036a14-3b25-5c59-8b02-772e085c59ac
-- title:
--   GLWeight Theory: v2rep graded
-- statement:
--   The GLWeight Theory construction uses the v2rep graded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/V2repExistsHwv.lean#L54-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/V2repExistsHwv.lean#L54-L60

import Definitions.hex_f2.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HighestWeightModuleBounds
import Definitions.hex_6f.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_V2repExistsHwv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.v2rep_graded [CharZero K] (E : GLOps n K V) (Z : Submodule K V) (hZ : ∀ a, ∀ x ∈ Z, E a a x ∈ Z)
    (x : V) (hx : x ∈ Z) (hw : x ∈ ⨆ ν, weightSp E ν) : x ∈ ⨆ ν, weightSp E ν ⊓ Z := by sorry

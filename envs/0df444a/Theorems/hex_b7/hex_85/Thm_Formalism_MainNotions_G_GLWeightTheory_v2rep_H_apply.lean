-- Prove2me | Theorems.hex_b7.hex_85.Thm_Formalism_MainNotions_G_GLWeightTheory_v2rep_H_apply
-- name    : Formalism.MainNotions.G.GLWeightTheory.v2rep_H_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:38:59.550402+00:00
-- url     : https://prove2.me/theorems/b78571d5-2858-5699-ad18-a41e3662a518
-- title:
--   GLWeight Theory: v2rep H apply
-- statement:
--   The GLWeight Theory construction uses the v2rep H apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/V2repExistsHwv.lean#L73-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/V2repExistsHwv.lean#L73-L83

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

theorem Formalism.MainNotions.G.GLWeightTheory.v2rep_H_apply (E : GLOps n K V) (ν : Fin n → ℤ) (x : V) (hx : x ∈ weightSp E ν) :
    heightOperator' E x = ((weightHeight' ν : ℤ) : K) • x := by sorry

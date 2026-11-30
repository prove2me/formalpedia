-- Prove2me | Theorems.hex_81.hex_08.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_highestWeightSpace_iff
-- name    : Formalism.MainNotions.G.GLWeightTheory.mem_highestWeightSpace_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:36:40.978054+00:00
-- url     : https://prove2.me/theorems/81080352-bdc3-5147-9239-1ba9a1d0a990
-- title:
--   GLWeight Theory: mem highest Weight Space iff
-- statement:
--   The GLWeight Theory construction uses the mem highest Weight Space iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExtremalProjectorOfReducibility.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExtremalProjectorOfReducibility.lean#L15-L17

import Definitions.hex_f1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FiltrationAdjointStable
import Definitions.hex_f8.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExtremalProjectorOfReducibility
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

theorem Formalism.MainNotions.G.GLWeightTheory.mem_highestWeightSpace_iff {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {E : GLOps n K V}
    {mu : Fin n → ℤ} {x : V} : x ∈ highestWeightSpace E mu ↔ x ∈ weightSp E mu ∧ ∀ a b : Fin n, a < b → E a b x = 0 := by sorry

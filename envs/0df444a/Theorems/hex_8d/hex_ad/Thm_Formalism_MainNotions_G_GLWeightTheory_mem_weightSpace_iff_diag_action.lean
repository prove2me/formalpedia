-- Prove2me | Theorems.hex_8d.hex_ad.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_weightSpace_iff_diag_action
-- name    : Formalism.MainNotions.G.GLWeightTheory.mem_weightSpace_iff_diag_action
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:13:24.357063+00:00
-- url     : https://prove2.me/theorems/8dad5f1b-bf99-4274-917b-fb07882bf758
-- title:
--   GLWeight Theory: mem weight Space iff diag action
-- statement:
--   The GLWeight Theory construction uses the mem weight Space iff diag action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/EnvelopingMonoidPreservesStable.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/EnvelopingMonoidPreservesStable.lean#L15-L17

import Definitions.hex_b3.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorFixedMem
import Definitions.hex_18.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EnvelopingMonoidPreservesStable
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

theorem Formalism.MainNotions.G.GLWeightTheory.mem_weightSpace_iff_diag_action (E : GLOps n K V) (mu : Fin n → ℤ) (x : V) :
    x ∈ weightSp E mu ↔ ∀ a, E a a x = (mu a : K) • x := by sorry

-- Prove2me | Theorems.hex_b8.hex_a1.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_common_kernel_iff
-- name    : Formalism.MainNotions.G.GLWeightTheory.mem_common_kernel_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:36:03.487124+00:00
-- url     : https://prove2.me/theorems/b8a13dd6-c1f2-4060-a33f-093d2f575714
-- title:
--   GLWeight Theory: mem common kernel iff
-- statement:
--   The GLWeight Theory construction uses the mem common kernel iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LoweringWordWeightOrNMinus.lean#L104-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LoweringWordWeightOrNMinus.lean#L104-L105

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
import Definitions.hex_6b.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringWordWeightOrNMinus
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
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.mem_common_kernel_iff {E : GLOps n K V} {x : V} : x ∈ commonKernelOperators E ↔ ∀ a b, E a b x = 0 := by sorry

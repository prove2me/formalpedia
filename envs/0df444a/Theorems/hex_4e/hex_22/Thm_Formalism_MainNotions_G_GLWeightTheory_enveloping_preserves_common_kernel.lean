-- Prove2me | Theorems.hex_4e.hex_22.Thm_Formalism_MainNotions_G_GLWeightTheory_enveloping_preserves_common_kernel
-- name    : Formalism.MainNotions.G.GLWeightTheory.enveloping_preserves_common_kernel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:36:26.927134+00:00
-- url     : https://prove2.me/theorems/4e22bfb7-c5c9-5f1f-ac53-9287dcc2c3fa
-- title:
--   GLWeight Theory: enveloping preserves common kernel
-- statement:
--   The GLWeight Theory construction uses the enveloping preserves common kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LoweringWordWeightOrNMinus.lean#L107-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LoweringWordWeightOrNMinus.lean#L107-L119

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

theorem Formalism.MainNotions.G.GLWeightTheory.enveloping_preserves_common_kernel {E : GLOps n K V} {u : Module.End K V} (hu : u ∈ Umon E) :
    ∀ y ∈ commonKernelOperators E, u y ∈ commonKernelOperators E := by sorry

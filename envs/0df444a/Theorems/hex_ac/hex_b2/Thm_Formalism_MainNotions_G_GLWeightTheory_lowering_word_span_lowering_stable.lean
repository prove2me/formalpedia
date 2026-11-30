-- Prove2me | Theorems.hex_ac.hex_b2.Thm_Formalism_MainNotions_G_GLWeightTheory_lowering_word_span_lowering_stable
-- name    : Formalism.MainNotions.G.GLWeightTheory.lowering_word_span_lowering_stable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:37:32.565317+00:00
-- url     : https://prove2.me/theorems/acb2cbc1-baf0-5d9c-80f0-fe3b9d122da1
-- title:
--   GLWeight Theory: lowering word span lowering stable
-- statement:
--   The GLWeight Theory construction uses the lowering word span lowering stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LoweringWordWeightOrNMinus.lean#L144-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LoweringWordWeightOrNMinus.lean#L144-L153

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

theorem Formalism.MainNotions.G.GLWeightTheory.lowering_word_span_lowering_stable {E : GLOps n K V} {v : V} {a b : Fin n} (hab : b < a) :
    ∀ y ∈ loweringWordSpan E v, E a b y ∈ loweringWordSpan E v := by sorry

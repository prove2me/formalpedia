-- Prove2me | Theorems.hex_4b.hex_68.Thm_Formalism_MainNotions_G_GLWeightTheory_simple_raising_kill_all_raising
-- name    : Formalism.MainNotions.G.GLWeightTheory.simple_raising_kill_all_raising
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:42:53.115575+00:00
-- url     : https://prove2.me/theorems/4b68eddd-0ec5-42f0-a792-bb66c1754f32
-- title:
--   GLWeight Theory: simple raising kill all raising
-- statement:
--   The GLWeight Theory construction uses the simple raising kill all raising property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FiltrationAdjointStable.lean#L122-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FiltrationAdjointStable.lean#L122-L145

import Definitions.hex_0a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionExtremalFormula
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_f1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FiltrationAdjointStable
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

theorem Formalism.MainNotions.G.GLWeightTheory.simple_raising_kill_all_raising {E : GLOps n K V} (hE : IsGLRep E) (y : V)
    (h : ∀ a b : Fin n, a.val + 1 = b.val → E a b y = 0) :
    ∀ (d : ℕ) (a b : Fin n), a.val + d + 1 = b.val → E a b y = 0 := by sorry

-- Prove2me | Theorems.hex_d1.hex_ec.Thm_Formalism_MainNotions_G_GLWeightTheory_heightSum_add_root
-- name    : Formalism.MainNotions.G.GLWeightTheory.heightSum_add_root
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:36:42.732131+00:00
-- url     : https://prove2.me/theorems/d1ec9f4b-260f-5595-b5af-cb0aba9c3e64
-- title:
--   GLWeight Theory: height Sum add root
-- statement:
--   The GLWeight Theory construction uses the height Sum add root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/EnvelopingMonoidPreservesStable.lean#L132-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/EnvelopingMonoidPreservesStable.lean#L132-L136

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

theorem Formalism.MainNotions.G.GLWeightTheory.heightSum_add_root (mu : Fin n → ℤ) (a b : Fin n) :
    weightHeightSum (mu + rootW a b) = weightHeightSum mu + ((a.val : ℤ) - (b.val : ℤ)) := by sorry

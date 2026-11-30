-- Prove2me | Theorems.hex_7e.hex_be.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_height_root_weights_add_root
-- name    : Formalism.MainNotions.G.GLWeightTheory.weight_height_root_weights_add_root
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:39:05.212541+00:00
-- url     : https://prove2.me/theorems/7ebe9af9-e2fb-50b9-8ef1-ad4cc2f28cec
-- title:
--   GLWeight Theory: weight height root weights add root
-- statement:
--   The GLWeight Theory construction uses the weight height root weights add root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/EquivariantKillsCyclicOfZero.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/EquivariantKillsCyclicOfZero.lean#L16-L20

import Definitions.hex_73.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionRangeTrivial
import Definitions.hex_25.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EquivariantKillsCyclicOfZero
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
variable {n : ℕ} {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

theorem Formalism.MainNotions.G.GLWeightTheory.weight_height_root_weights_add_root (nu : Fin n → ℤ) (a b : Fin n) :
    weightHeightRootWeights (nu + rootW a b) = weightHeightRootWeights nu + (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) := by sorry

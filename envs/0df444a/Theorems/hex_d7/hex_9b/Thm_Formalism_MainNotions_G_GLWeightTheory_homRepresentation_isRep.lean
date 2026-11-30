-- Prove2me | Theorems.hex_d7.hex_9b.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_isRep
-- name    : Formalism.MainNotions.G.GLWeightTheory.homRepresentation_isRep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:16:50.712163+00:00
-- url     : https://prove2.me/theorems/d79baf7e-7bf1-553a-831b-fe17d6d2d5a5
-- title:
--   GLWeight Theory: hom Representation is Rep
-- statement:
--   The GLWeight Theory construction uses the hom Representation is Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightProjectionDiagonalApplyEqSmul.lean#L67-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightProjectionDiagonalApplyEqSmul.lean#L67-L99

import Definitions.hex_64.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightSpaceEqBotOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightProjectionDiagonalApplyEqSmul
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

theorem Formalism.MainNotions.G.GLWeightTheory.homRepresentation_isRep [CharZero K] [FiniteDimensional K V] [FiniteDimensional K V'] (E : GLOps n K V)
    (E' : GLOps n K V') (hE : IsGLRep E) (hE' : IsGLRep E') : IsGLRep (homRepresentation E E') := by sorry

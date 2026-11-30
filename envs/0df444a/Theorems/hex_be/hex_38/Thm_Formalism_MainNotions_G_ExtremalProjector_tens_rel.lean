-- Prove2me | Theorems.hex_be.hex_38.Thm_Formalism_MainNotions_G_ExtremalProjector_tens_rel
-- name    : Formalism.MainNotions.G.ExtremalProjector.tens_rel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:33:08.692132+00:00
-- url     : https://prove2.me/theorems/be38b160-9c7a-5a86-9bb7-09218865a328
-- title:
--   Extremal Projector: tens rel
-- statement:
--   The Extremal Projector construction uses the tens rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RestTruncOfNil.lean#L123-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RestTruncOfNil.lean#L123-L138

import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
import Definitions.hex_2a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestTruncOfNil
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.ExtremalProjector.tens_rel {E : GLOps n K V} (hE : IsGLRep E) (a b c d : Fin n) :
    tensOps E a b * tensOps E c d - tensOps E c d * tensOps E a b =
      (if b = c then tensOps E a d else 0) - (if d = a then tensOps E c b else 0) := by sorry

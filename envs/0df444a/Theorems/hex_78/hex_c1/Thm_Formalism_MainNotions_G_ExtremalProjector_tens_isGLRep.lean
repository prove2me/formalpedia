-- Prove2me | Theorems.hex_78.hex_c1.Thm_Formalism_MainNotions_G_ExtremalProjector_tens_isGLRep
-- name    : Formalism.MainNotions.G.ExtremalProjector.tens_isGLRep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:33:09.006992+00:00
-- url     : https://prove2.me/theorems/78c1532f-3295-5cb5-891f-63ead31ea7fb
-- title:
--   Extremal Projector: tens is GLRep
-- statement:
--   The Extremal Projector construction uses the tens is GLRep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RestTruncOfNil.lean#L161-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RestTruncOfNil.lean#L161-L174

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

theorem Formalism.MainNotions.G.ExtremalProjector.tens_isGLRep [FiniteDimensional K V] {E : GLOps n K V} (hE : IsGLRep E) : IsGLRep (tensOps E) := by sorry

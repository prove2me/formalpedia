-- Prove2me | Theorems.hex_84.hex_01.Thm_Formalism_MainNotions_G_ExtremalProjector_tensOps_apply
-- name    : Formalism.MainNotions.G.ExtremalProjector.tensOps_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:01:11.030969+00:00
-- url     : https://prove2.me/theorems/84017b9a-22ea-4175-96ab-a57944cfb542
-- title:
--   Extremal Projector: tens Ops apply
-- statement:
--   The Extremal Projector construction uses the tens Ops apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RestTruncOfNil.lean#L119-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RestTruncOfNil.lean#L119-L121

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

theorem Formalism.MainNotions.G.ExtremalProjector.tensOps_apply (E : GLOps n K V) (x y : Fin n) (w : Fin n → V) (i : Fin n) :
    tensOps E x y w i = E x y (w i) + if i = x then w y else 0 := by sorry

-- Prove2me | Theorems.hex_71.hex_02.Thm_Formalism_MainNotions_G_ExtremalProjector_pf_mem
-- name    : Formalism.MainNotions.G.ExtremalProjector.pf_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:02:27.576056+00:00
-- url     : https://prove2.me/theorems/7102c2a5-c889-4ce3-99b4-c5100776091c
-- title:
--   Extremal Projector: pf mem
-- statement:
--   The Extremal Projector construction uses the pf mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RestTruncOfNil.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RestTruncOfNil.lean#L32-L36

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
variable {n : ℕ} {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem Formalism.MainNotions.G.ExtremalProjector.pf_mem (A : GLOps n K W) (S : Submodule K W) (x y : Fin n) (h1 : ∀ w ∈ S, A x y w ∈ S)
    (h2 : ∀ w ∈ S, A y x w ∈ S) (c T : ℕ) (w : W) (hw : w ∈ S) : pf A x y c T w ∈ S := by sorry

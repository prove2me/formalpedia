-- Prove2me | Theorems.hex_b6.hex_90.Thm_Formalism_MainNotions_G_ExtremalProjector_pf_sub
-- name    : Formalism.MainNotions.G.ExtremalProjector.pf_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:33:00.36423+00:00
-- url     : https://prove2.me/theorems/b690f521-5acd-5a8b-8177-9b6b5332fe1d
-- title:
--   Extremal Projector: pf sub
-- statement:
--   The Extremal Projector construction uses the pf sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RestTruncOfNil.lean#L79-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RestTruncOfNil.lean#L79-L86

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

theorem Formalism.MainNotions.G.ExtremalProjector.pf_sub (E : GLOps n K V) (a b : Fin n) (c T : ℕ) (x : V) :
    pf E a b c T x - x ∈ LinearMap.range (E b a) := by sorry

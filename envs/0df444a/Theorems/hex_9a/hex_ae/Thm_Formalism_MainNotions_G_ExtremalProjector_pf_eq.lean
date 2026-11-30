-- Prove2me | Theorems.hex_9a.hex_ae.Thm_Formalism_MainNotions_G_ExtremalProjector_pf_eq
-- name    : Formalism.MainNotions.G.ExtremalProjector.pf_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:55:04.468598+00:00
-- url     : https://prove2.me/theorems/9aaef442-d7c1-5aad-898c-a735a7bfdf7e
-- title:
--   Extremal Projector: pf eq
-- statement:
--   The Extremal Projector construction uses the pf eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CommPow.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CommPow.lean#L35-L46

import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
import Definitions.hex_34.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CommPow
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

theorem Formalism.MainNotions.G.ExtremalProjector.pf_eq (E : GLOps n K V) (a b : Fin n) (s T : ℕ) :
    pf E a b s T = ∑ k ∈ Finset.range (T + 1), cA K s k • ((E b a) ^ k * (E a b) ^ k) := by sorry

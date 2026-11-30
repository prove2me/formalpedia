-- Prove2me | Theorems.hex_61.hex_38.Thm_Formalism_MainNotions_G_ExtremalProjector_dual_mem
-- name    : Formalism.MainNotions.G.ExtremalProjector.dual_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:51:39.952052+00:00
-- url     : https://prove2.me/theorems/6138b85f-bb9f-526d-91b6-2af2e5c3bf36
-- title:
--   Extremal Projector: dual mem
-- statement:
--   The Extremal Projector construction uses the dual mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RestPairOf.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RestPairOf.lean#L38-L42

import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
import Definitions.hex_51.hex_d1.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPairOf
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

theorem Formalism.MainNotions.G.ExtremalProjector.dual_mem (E : GLOps n K V) (ν : Fin n → ℤ) (x : V) :
    x ∈ weightSp (dualOps E) (-ν) ↔ x ∈ weightSp E ν := by sorry

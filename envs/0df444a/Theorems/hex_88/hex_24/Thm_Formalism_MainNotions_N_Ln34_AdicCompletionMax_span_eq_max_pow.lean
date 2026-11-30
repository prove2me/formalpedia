-- Prove2me | Theorems.hex_88.hex_24.Thm_Formalism_MainNotions_N_Ln34_AdicCompletionMax_span_eq_max_pow
-- name    : Formalism.MainNotions.N.Ln34.AdicCompletionMax.span_eq_max_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:21:03.837804+00:00
-- url     : https://prove2.me/theorems/8824f2b8-431f-4da9-9d77-65a805808191
-- title:
--   Adic Completion Max: span eq max pow
-- statement:
--   The Adic Completion Max construction uses the span eq max pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/IsAdicCompleteMax.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/IsAdicCompleteMax.lean#L9-L18

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_IsAdicCompleteMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.AdicCompletionMax
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.N.Ln34.AdicCompletionMax.span_eq_max_pow {p : O} (hp0 : p ≠ 0) (hpm : p ∈ IsLocalRing.maximalIdeal O) :
    ∃ k : ℕ, 1 ≤ k ∧ Ideal.span {p} = IsLocalRing.maximalIdeal O ^ k := by sorry

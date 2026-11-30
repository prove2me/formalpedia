-- Prove2me | Theorems.hex_b5.hex_7a.Thm_Formalism_MainNotions_UnusedSlot80_UGen_span_le_card
-- name    : Formalism.MainNotions.UnusedSlot80.UGen.span_le_card
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:30:22.563419+00:00
-- url     : https://prove2.me/theorems/b57a7a3b-29c9-4683-95d6-91fa978b0fd2
-- title:
--   UGen: span le card
-- statement:
--   The UGen construction uses the span le card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GenOfKiller.lean#L5-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GenOfKiller.lean#L5-L32

import Mathlib
import Definitions.hex_8d.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_GenOfKiller
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UGen

theorem Formalism.MainNotions.UnusedSlot80.UGen.span_le_card {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M] {g : ℕ} (v : Fin g → M) (N : Submodule R M)
    (hN : N ≤ Submodule.span R (Set.range v)) :
    ∃ (g₀ : ℕ) (w : Fin g₀ → M), g₀ ≤ g ∧ (∀ i, w i ∈ N) ∧
      N = Submodule.span R (Set.range w) := by sorry

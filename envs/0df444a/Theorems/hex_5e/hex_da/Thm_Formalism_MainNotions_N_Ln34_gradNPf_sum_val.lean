-- Prove2me | Theorems.hex_5e.hex_da.Thm_Formalism_MainNotions_N_Ln34_gradNPf_sum_val
-- name    : Formalism.MainNotions.N.Ln34.gradNPf_sum_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:57:30.987797+00:00
-- url     : https://prove2.me/theorems/5edadbe8-7bac-4b77-b0cf-67458ba1bc7a
-- title:
--   Ln34: grad NPf sum val
-- statement:
--   The Ln34 construction uses the grad NPf sum val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/GradNPfC.lean#L216-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/GradNPfC.lean#L216-L223

import Mathlib
import Definitions.hex_8d.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Finset
variable {L O : Type*} [Field L] [CommRing O] (v : AddValuation L (WithTop ℚ)) (ι : O →+* L)
  (hι : Function.Injective ι) (hR : ∀ x : L, 0 ≤ v x ↔ ∃ a : O, ι a = x)

theorem Formalism.MainNotions.N.Ln34.gradNPf_sum_val (l : ℕ) [hp : Fact l.Prime] (N : ℕ) :
    ∑ y ∈ Ico 1 (N + 1), (1 + padicValNat l y) = N + padicValNat l N.factorial := by sorry

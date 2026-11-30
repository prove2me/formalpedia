-- Prove2me | Theorems.hex_62.hex_e7.Thm_Formalism_MainNotions_N_Ln34_gradNPf_isUnit_of_v
-- name    : Formalism.MainNotions.N.Ln34.gradNPf_isUnit_of_v
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:56:57.645496+00:00
-- url     : https://prove2.me/theorems/62e791d1-f04c-4bcf-8116-848f54d271ff
-- title:
--   Ln34: grad NPf is Unit of v
-- statement:
--   The Ln34 construction uses the grad NPf is Unit of v property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/GradNPfC.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/GradNPfC.lean#L16-L32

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
include hι hR

theorem Formalism.MainNotions.N.Ln34.gradNPf_isUnit_of_v (a : O) (ha : v (ι a) = 0) : IsUnit a := by sorry

-- Prove2me | Theorems.hex_a7.hex_6f.Thm_Formalism_MainNotions_N_Ln34_gradNPf_sub_one
-- name    : Formalism.MainNotions.N.Ln34.gradNPf_sub_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:24:56.25984+00:00
-- url     : https://prove2.me/theorems/a76f96d1-b71a-432a-8087-d335f91b385a
-- title:
--   Ln34: grad NPf sub one
-- statement:
--   The Ln34 construction uses the grad NPf sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/GradNPfC.lean#L114-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/GradNPfC.lean#L114-L131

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

theorem Formalism.MainNotions.N.Ln34.gradNPf_sub_one (lO x : O) (hl : v (ι lO) = 1) (hx : v (ι x - 1) = 1) :
    ∃ t : O, IsUnit t ∧ x - 1 = lO * t := by sorry

-- Prove2me | Theorems.hex_9f.hex_62.Thm_Formalism_MainNotions_LemmaBAlt_colOK_of_path
-- name    : Formalism.MainNotions.LemmaBAlt.colOK_of_path
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:23:07.540137+00:00
-- url     : https://prove2.me/theorems/9f62c58e-3230-55fc-8db1-883868075f7c
-- title:
--   Lemma BAlt: col OK of path
-- statement:
--   The Lemma BAlt construction uses the col OK of path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColOKOfPath.lean#L58-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColOKOfPath.lean#L58-L98

import Definitions.hex_2d.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnCongruence
import Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.colOK_of_path [NeZero r] (LL : LiftLetters (Fin N)) (B : Fin N → ℕ) (hK : N + r ≤ K)
    (P : PPath (r + K) N LL.toLetters B) (c : ℤ) : ColOK LL P.mu c := by sorry

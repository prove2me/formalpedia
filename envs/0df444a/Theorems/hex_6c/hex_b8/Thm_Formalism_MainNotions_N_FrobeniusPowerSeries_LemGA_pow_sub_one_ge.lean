-- Prove2me | Theorems.hex_6c.hex_b8.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_pow_sub_one_ge
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA.pow_sub_one_ge
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:22:34.862798+00:00
-- url     : https://prove2.me/theorems/6cb8bc93-2b70-489f-ba51-7131be3addaa
-- title:
--   Lem GA: pow sub one ge
-- statement:
--   The Lem GA construction uses the pow sub one ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LeValOneAddPowSub.lean#L51-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LeValOneAddPowSub.lean#L51-L61

import Mathlib
import Definitions.hex_a6.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LeValOneAddPowSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
variable {LL : Type*} [Field LL] (v : AddValuation LL (WithTop ℚ))

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA.pow_sub_one_ge {y : LL} {a : WithTop ℚ} (ha : 0 < a) (h : v (y - 1) = a) (k : ℕ) :
    a ≤ v (y ^ k - 1) := by sorry

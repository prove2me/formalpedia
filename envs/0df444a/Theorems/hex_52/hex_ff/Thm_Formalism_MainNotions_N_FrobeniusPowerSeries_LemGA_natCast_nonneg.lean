-- Prove2me | Theorems.hex_52.hex_ff.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_natCast_nonneg
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA.natCast_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:20:27.176216+00:00
-- url     : https://prove2.me/theorems/52ff34b8-458f-5086-a74e-29bfc4128b4c
-- title:
--   Lem GA: nat Cast nonneg
-- statement:
--   The Lem GA construction uses the nat Cast nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LeValOneAddPowSub.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LeValOneAddPowSub.lean#L15-L20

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA.natCast_nonneg (n : ℕ) : 0 ≤ v (n : LL) := by sorry

-- Prove2me | Theorems.hex_bc.hex_b1.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_intCast_nonneg
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA.intCast_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:24:22.783836+00:00
-- url     : https://prove2.me/theorems/bcb1bd09-eeb6-5135-a386-01c03cf1b3ee
-- title:
--   Lem GA: int Cast nonneg
-- statement:
--   The Lem GA construction uses the int Cast nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LeValOneAddPowSub.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LeValOneAddPowSub.lean#L22-L25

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA.intCast_nonneg (z : ℤ) : 0 ≤ v (z : LL) := by sorry

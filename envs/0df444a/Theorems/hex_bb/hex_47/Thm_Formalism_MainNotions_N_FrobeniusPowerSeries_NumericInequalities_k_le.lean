-- Prove2me | Theorems.hex_bb.hex_47.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_NumericInequalities_k_le
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities.k_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:35:55.621244+00:00
-- url     : https://prove2.me/theorems/bb4734ca-7f8c-5c3e-9ef6-90d7e07532bc
-- title:
--   Numeric Inequalities: k le
-- statement:
--   The Numeric Inequalities construction uses the k le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/InvSubOneSqLeInv.lean#L143-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/InvSubOneSqLeInv.lean#L143-L157

import Mathlib
import Definitions.hex_7c.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InvSubOneSqLeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities
variable {x : ℝ}

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities.k_le (hx : 11 ≤ x) :
    (x - 1)⁻¹ - x⁻¹ + (x - 1)⁻¹ * (x - 2)⁻¹ ≤ 22 / 9 * x⁻¹ ^ 2 := by sorry

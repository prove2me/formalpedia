-- Prove2me | Theorems.hex_90.hex_1d.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_NumericInequalities_q_le
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities.q_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:57:30.86503+00:00
-- url     : https://prove2.me/theorems/901dc62d-3263-441b-91ab-65960848c8dd
-- title:
--   Numeric Inequalities: q le
-- statement:
--   The Numeric Inequalities construction uses the q le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/InvSubOneSqLeInv.lean#L67-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/InvSubOneSqLeInv.lean#L67-L80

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities.q_le (hx : 11 ≤ x) : x / (x - 1) ^ 2 ≤ 121 / 100 * x⁻¹ := by sorry

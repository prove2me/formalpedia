-- Prove2me | Theorems.hex_c5.hex_14.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_NumericInequalities_p_le
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities.p_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:57:18.844446+00:00
-- url     : https://prove2.me/theorems/c514daa5-891a-5bd4-a133-ecd4ce80bebf
-- title:
--   Numeric Inequalities: p le
-- statement:
--   The Numeric Inequalities construction uses the p le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/InvSubOneSqLeInv.lean#L22-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/InvSubOneSqLeInv.lean#L22-L35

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities.p_le (hx : 11 ≤ x) : (x - 1)⁻¹ ≤ 1 / 10 := by sorry

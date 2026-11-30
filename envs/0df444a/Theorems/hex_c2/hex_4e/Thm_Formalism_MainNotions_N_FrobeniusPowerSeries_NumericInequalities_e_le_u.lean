-- Prove2me | Theorems.hex_c2.hex_4e.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_NumericInequalities_e_le_u
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities.e_le_u
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:33:53.871778+00:00
-- url     : https://prove2.me/theorems/c24e6c23-3681-45bb-842c-d17db6c3d451
-- title:
--   Numeric Inequalities: e le u
-- statement:
--   The Numeric Inequalities construction uses the e le u property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/InvSubOneSqLeInv.lean#L82-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/InvSubOneSqLeInv.lean#L82-L95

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities.e_le_u (hx : 11 ≤ x) : (x - 2)⁻¹ ≤ 11 / 9 * x⁻¹ := by sorry

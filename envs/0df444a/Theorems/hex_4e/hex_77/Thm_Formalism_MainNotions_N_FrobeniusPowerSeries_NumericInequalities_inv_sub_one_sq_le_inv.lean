-- Prove2me | Theorems.hex_4e.hex_77.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_NumericInequalities_inv_sub_one_sq_le_inv
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities.inv_sub_one_sq_le_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:33:33.133066+00:00
-- url     : https://prove2.me/theorems/4e77ad8f-e6f7-4815-90aa-6283eaddf5dc
-- title:
--   Numeric Inequalities: inv sub one sq le inv
-- statement:
--   The Numeric Inequalities construction uses the inv sub one sq le inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/InvSubOneSqLeInv.lean#L112-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/InvSubOneSqLeInv.lean#L112-L125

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities.inv_sub_one_sq_le_inv (hx : 11 ≤ x) : (x - 1)⁻¹ ^ 2 ≤ x⁻¹ := by sorry

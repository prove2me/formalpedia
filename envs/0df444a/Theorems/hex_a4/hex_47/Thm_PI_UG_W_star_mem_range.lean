-- Prove2me | Theorems.hex_a4.hex_47.Thm_PI_UG_W_star_mem_range
-- name    : PI.UG.W.star_mem_range
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T08:29:44.336216+00:00
-- url     : https://prove2.me/theorems/a4479a7d-c809-5e80-b3a9-09f7c9ead477
-- title:
--   W: star mem range
-- statement:
--   The W construction uses the star mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnimodularGenus/StdLatEqSpan.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnimodularGenus/StdLatEqSpan.lean#L19-L21

import Mathlib
import Definitions.hex_f1.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularGenus_Development
import Definitions.hex_33.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularGenus_StdLatEqSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open PI PI.UG PI.UG.W

theorem PI.UG.W.star_mem_range (E : Type) [Field E] [NumberField E] [StarRing E] (r : 𝓞 E) :
    star (algebraMap (𝓞 E) E r) ∈ Set.range (algebraMap (𝓞 E) E) := by sorry

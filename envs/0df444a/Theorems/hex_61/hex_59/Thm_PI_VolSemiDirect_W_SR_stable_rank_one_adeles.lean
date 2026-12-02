-- Prove2me | Theorems.hex_61.hex_59.Thm_PI_VolSemiDirect_W_SR_stable_rank_one_adeles
-- name    : PI.VolSemiDirect.W.SR.stable_rank_one_adeles
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T08:36:59.574245+00:00
-- url     : https://prove2.me/theorems/615922bf-9e69-5afe-956e-8b5761d56d24
-- title:
--   SR: stable rank one adeles
-- statement:
--   The SR construction uses the stable rank one adeles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/HasStableRangeOne.lean#L109-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/HasStableRangeOne.lean#L109-L111

import Mathlib
import Definitions.hex_e3.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_CjDefs
import Definitions.hex_ea.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_HasStableRangeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.SR
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped RestrictedProduct

theorem PI.VolSemiDirect.W.SR.stable_rank_one_adeles : Cj.AdeleStableRankOne := by sorry

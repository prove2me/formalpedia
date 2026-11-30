-- Prove2me | Theorems.hex_d3.hex_8b.Thm_PI_VolStabSW_LocalCountingSum_cnt_summable
-- name    : PI.VolStabSW.LocalCountingSum.cnt_summable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:08:17.522345+00:00
-- url     : https://prove2.me/theorems/d38b9f0d-038c-4274-a9d8-e8e19833611b
-- title:
--   Local Counting Sum: cnt summable
-- statement:
--   The Local Counting Sum construction uses the cnt summable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocDensQ.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocDensQ.lean#L42-L50

import Mathlib
import Definitions.hex_3c.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensSt
import Definitions.hex_48.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open NumberField IsDedekindDomain Filter Asymptotics
open scoped nonZeroDivisors
open PI.VolStabSW.LocalCountingSum
variable (K : Type) [Field K] [NumberField K]

theorem PI.VolStabSW.LocalCountingSum.cnt_summable : Summable fun n : ℕ ↦ cnt K n / (n : ℝ) ^ 2 := by sorry

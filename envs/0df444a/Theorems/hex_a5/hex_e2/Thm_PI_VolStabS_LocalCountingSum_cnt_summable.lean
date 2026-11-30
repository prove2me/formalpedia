-- Prove2me | Theorems.hex_a5.hex_e2.Thm_PI_VolStabS_LocalCountingSum_cnt_summable
-- name    : PI.VolStabS.LocalCountingSum.cnt_summable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:59:11.490396+00:00
-- url     : https://prove2.me/theorems/a5e21612-0ecf-5bf8-ba0a-563cb810cdeb
-- title:
--   Local Counting Sum: cnt summable
-- statement:
--   The Local Counting Sum construction uses the cnt summable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensQ.lean#L76-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensQ.lean#L76-L89

import Mathlib
import Definitions.hex_e4.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensSt
import Definitions.hex_d9.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open NumberField IsDedekindDomain Filter Asymptotics
open scoped nonZeroDivisors
open PI.VolStabS.LocalCountingSum
variable (K : Type) [Field K] [NumberField K]

theorem PI.VolStabS.LocalCountingSum.cnt_summable : Summable fun n : ℕ ↦ cnt K n / (n : ℝ) ^ 2 := by sorry

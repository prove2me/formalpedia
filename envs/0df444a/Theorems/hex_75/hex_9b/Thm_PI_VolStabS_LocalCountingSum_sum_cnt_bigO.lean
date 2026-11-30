-- Prove2me | Theorems.hex_75.hex_9b.Thm_PI_VolStabS_LocalCountingSum_sum_cnt_bigO
-- name    : PI.VolStabS.LocalCountingSum.sum_cnt_bigO
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:58:50.947149+00:00
-- url     : https://prove2.me/theorems/759b8e3e-4457-57b2-957a-ef42cb124a24
-- title:
--   Local Counting Sum: sum cnt big O
-- statement:
--   The Local Counting Sum construction uses the sum cnt big O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensQ.lean#L61-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensQ.lean#L61-L74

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

theorem PI.VolStabS.LocalCountingSum.sum_cnt_bigO :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, cnt K k) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by sorry

-- Prove2me | Theorems.hex_4f.hex_8f.Thm_PI_VolStabSW_LocalCountingSum_sum_cnt
-- name    : PI.VolStabSW.LocalCountingSum.sum_cnt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:12:16.331878+00:00
-- url     : https://prove2.me/theorems/4f8f1110-94b3-5d61-a2f6-50bac5590465
-- title:
--   Local Counting Sum: sum cnt
-- statement:
--   The Local Counting Sum construction uses the sum cnt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocDensQ.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocDensQ.lean#L17-L29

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

theorem PI.VolStabSW.LocalCountingSum.sum_cnt (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, cnt K k =
    (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ n} : ℝ) := by sorry

-- Prove2me | Theorems.hex_d6.hex_99.Thm_GlobalTheory_IdealZetaSum_sum_zeta_pow_mul_rpow_le
-- name    : GlobalTheory.IdealZetaSum.sum_zeta_pow_mul_rpow_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:44:02.757811+00:00
-- url     : https://prove2.me/theorems/d699568e-176b-403e-b63f-6c88b6ac5c5b
-- title:
--   Ideal Zeta Sum: sum zeta pow mul rpow le
-- statement:
--   The Ideal Zeta Sum construction uses the sum zeta pow mul rpow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumAbsNormRpowNegLeDedekindZetaBound.lean#L39-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumAbsNormRpowNegLeDedekindZetaBound.lean#L39-L73

import Mathlib
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_8c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIdealInClassOfNormLeSqrtDiscr
import Definitions.hex_08.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumAbsNormRpowNegLeDedekindZetaBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Finset
open scoped ArithmeticFunction.zeta
open GlobalTheory GlobalTheory.IdealZetaSum

theorem GlobalTheory.IdealZetaSum.sum_zeta_pow_mul_rpow_le (s : ℝ) (N k : ℕ) :
    ∑ n ∈ Ioc 0 N, (((ζ ^ k : ArithmeticFunction ℕ) n : ℕ) : ℝ) * (n : ℝ) ^ (-s)
      ≤ (∑ n ∈ Ioc 0 N, (n : ℝ) ^ (-s)) ^ k := by sorry

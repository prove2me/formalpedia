-- Prove2me | Theorems.hex_5b.hex_50.Thm_PiNormality_RestrictedComparison_powerDenominatorLowerBound_of_aggregates
-- name    : PiNormality.RestrictedComparison.powerDenominatorLowerBound_of_aggregates
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:04:06.499488+00:00
-- url     : https://prove2.me/theorems/5b508d00-f853-554e-ada9-eda1e9ab1181
-- title:
--   Power-denominator approximation from the three determinant estimates
-- statement:
--   Arbitrarily large surjective interpolation matrices supply nonzero minors. For fixed-base admissible data the analytic upper bound and arithmetic lower bound on the same minors yield the lower bound for approximation by fractions with power denominators.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchRestrictedComparison.lean#L175-L189

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_4e.hex_d2.Def_PiBaseB_Approximation_Parameters
import Definitions.hex_f3.hex_fc.Def_PiBaseB_ResearchRestrictedComparison
import Definitions.hex_88.hex_3f.Def_PiBaseB_ResearchRestrictedParameters

/-! Terminal implications for power-denominator approximations, with the analytic,
interpolation, and improved arithmetic inputs stated separately. -/

open Filter
open scoped Topology
open OAI OAI.PiExponent PiNormality.RestrictedParameters

namespace PiNormality.RestrictedComparison

theorem powerDenominatorLowerBound_of_aggregates {b : ℕ} (hb : 2 ≤ b)
    (geometry : GlobalInterpolationStatement b) (analytic : AnalyticAggregateStatement b)
    (arithmetic : ArithmeticAggregateStatement b) : PowerDenominatorLowerBound b := by sorry

end PiNormality.RestrictedComparison

-- Prove2me | Theorems.hex_62.hex_16.Thm_PiNormality_RestrictedComparison_pi_power_denominator_lower_bound
-- name    : PiNormality.RestrictedComparison.pi_power_denominator_lower_bound
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:04:11.683163+00:00
-- url     : https://prove2.me/theorems/6216f122-eaa1-55f3-8288-cb653a6bd7ee
-- title:
--   Approximation of pi by fractions with power denominators
-- statement:
--   For each integer $b\ge2$ and each $\varepsilon>0$, the inequality $|\pi-p/b^n|>(b^n)^{-(1+\varepsilon)}$ holds for every integer $p$ at all sufficiently large exponents $n$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchRestrictedConclusion.lean#L11-L17

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_2a.hex_93.Def_PiBaseB_ResearchRestrictedAnalysis
import Definitions.hex_f3.hex_fc.Def_PiBaseB_ResearchRestrictedComparison
import Definitions.hex_88.hex_3f.Def_PiBaseB_ResearchRestrictedParameters

open Filter

namespace PiNormality.RestrictedComparison

/-- For a fixed integer base, all approximations to π with exponent above one
fail at sufficiently late powers of that base. -/
theorem pi_power_denominator_lower_bound (b : ℕ) (hb : 2 ≤ b) :
    PowerDenominatorLowerBound b := by sorry

end PiNormality.RestrictedComparison

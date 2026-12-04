-- Prove2me | Theorems.hex_4f.hex_6d.Thm_PiNormality_RestrictedComparison_arithmeticAggregate
-- name    : PiNormality.RestrictedComparison.arithmeticAggregate
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:01:26.117998+00:00
-- url     : https://prove2.me/theorems/4f6d93a5-e32c-5ee2-a21d-bb7c74aea00c
-- title:
--   The fixed-base arithmetic determinant estimate
-- statement:
--   For each integer base at least two, fixed-base admissible data with exponent greater than one satisfy the arithmetic lower estimate for selected nonzero minors.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchRestrictedArithmetic.lean#L9-L45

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

open Filter OAI OAI.PiExponent PiNormality.RestrictedParameters
open scoped Topology

namespace PiNormality.RestrictedComparison

theorem arithmeticAggregate {b : ℕ} (hb : 2 ≤ b) : ArithmeticAggregateStatement b := by sorry

end PiNormality.RestrictedComparison

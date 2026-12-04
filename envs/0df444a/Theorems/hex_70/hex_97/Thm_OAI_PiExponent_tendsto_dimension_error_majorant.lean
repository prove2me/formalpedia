-- Prove2me | Theorems.hex_70.hex_97.Thm_OAI_PiExponent_tendsto_dimension_error_majorant
-- name    : OAI.PiExponent.tendsto_dimension_error_majorant
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:49.020241+00:00
-- url     : https://prove2.me/theorems/7097727f-ee2f-55d6-9723-b84fd0163c2d
-- title:
--   Decay of the geometric dimension-error majorant
-- statement:
--   Under the specified parameter inequalities, the sum of the linear-times-geometric term and the pure geometric term tends to zero as the dimension increases.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/LocalAlgebra/Dimension.lean#L116-L131

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation

namespace OAI

noncomputable section

open Filter
open scoped Topology

namespace PiExponent

theorem tendsto_dimension_error_majorant (theta B C a b : ℝ)
    (hB : 0 < B) (hC : 0 < C) (hsmall : C * B < 1)
    (hlarge : 1 < C * theta / B) :
    Tendsto (fun m : ℕ => (a * (m : ℝ) + b) / (C * theta / B) ^ m +
      100 * (C * B) ^ m) atTop (𝓝 0) := by sorry

end PiExponent

end

end OAI

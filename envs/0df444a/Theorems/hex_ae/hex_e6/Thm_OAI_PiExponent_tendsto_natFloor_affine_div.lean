-- Prove2me | Theorems.hex_ae.hex_e6.Thm_OAI_PiExponent_tendsto_natFloor_affine_div
-- name    : OAI.PiExponent.tendsto_natFloor_affine_div
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:29.786934+00:00
-- url     : https://prove2.me/theorems/aee6f7ff-8925-5a8f-92ed-89e8a14f8f8d
-- title:
--   The leading term of a rounded affine function
-- statement:
--   For real a>0 and b, the natural-number floor of ax+b, divided by x, tends to a as x tends to positive infinity.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Polynomials/SimplexFloor.lean#L14-L31

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation

namespace OAI

open Filter Topology

namespace PiExponent

theorem tendsto_natFloor_affine_div {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x : ℝ => (⌊a * x + b⌋₊ : ℝ) / x) atTop (𝓝 a) := by sorry

end PiExponent

end OAI

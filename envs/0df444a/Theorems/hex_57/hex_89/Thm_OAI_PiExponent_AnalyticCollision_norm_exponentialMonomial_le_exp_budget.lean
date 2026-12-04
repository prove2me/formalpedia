-- Prove2me | Theorems.hex_57.hex_89.Thm_OAI_PiExponent_AnalyticCollision_norm_exponentialMonomial_le_exp_budget
-- name    : OAI.PiExponent.AnalyticCollision.norm_exponentialMonomial_le_exp_budget
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:56:35.843388+00:00
-- url     : https://prove2.me/theorems/578908d8-fdc4-56fe-bb14-d87732cf7d35
-- title:
--   A disk bound for an exponential monomial
-- statement:
--   The amplitude, frequency and degree constraints bound the norm of the exponential monomial uniformly on the disk of radius R. The exponent in the bound is linear in the height.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Analysis/AnalyticCollision.lean#L140-L168

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation

namespace OAI

open scoped BigOperators
open Complex Finset

namespace PiExponent.AnalyticCollision

theorem norm_exponentialMonomial_le_exp_budget (b h : ℂ) (d A : ℕ)
    {z : ℂ} {R H w0 wstar : ℝ} (hR : 1 ≤ R) (hH : 0 ≤ H)
    (hw0 : 0 < w0) (hws : 0 < wstar) (hz : ‖z‖ ≤ R)
    (hb : ‖b‖ ≤ (2 : ℝ) ^ A) (hh : ‖h‖ ≤ H / w0)
    (hd : d ≤ A) (hA : (A : ℝ) ≤ H / wstar) :
    ‖exponentialMonomial b h d z‖ ≤
      Real.exp (H * (R / w0 + Real.log (2 * R) / wstar)) := by sorry

end PiExponent.AnalyticCollision

end OAI

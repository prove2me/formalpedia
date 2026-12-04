-- Prove2me | Theorems.hex_56.hex_c0.Thm_PiNormality_PaperAnalysis_analytic_upper_bound
-- name    : PiNormality.PaperAnalysis.analytic_upper_bound
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:01:15.574859+00:00
-- url     : https://prove2.me/theorems/56c0b206-6aed-5522-a33b-6ea011a72dee
-- title:
--   A vanishing-remainder upper bound for interpolation minors
-- statement:
--   One function tending to zero controls the remainder in the analytic bound for all nonzero selected minors of the admissible data. The two competing decay terms come from label collisions and from the accuracy of the approximations.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchPaperAnalysis.lean#L514-L532

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_ba.hex_0c.Def_PiBaseB_ResearchPaperAnalysis

/-!
# Interpolation, simplex estimates, analytic estimate and parameters in the paper

The analytic proof adapts `OAI.PiExponent.LiteralAnalytic` from the openai/math
repository at commit 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache 2.0).
It applies to each finite tuple of approximations before any geometric or
arithmetic parameter selection.
-/

open scoped BigOperators Topology
open Filter OAI OAI.PiExponent
open PiNormality.RestrictedComparison (collisionConstant)

namespace PiNormality.PaperAnalysis

namespace AnalyticData

variable {nu : ℝ} (d : AnalyticData nu)

end AnalyticData

/-- Proposition 2.3. The same remainder works for every choice of columns.
All scale and cutoff parameters may be chosen before imposing any
interpolation, collision margin or arithmetic parameter conditions. -/
theorem analytic_upper_bound {nu : ℝ} (d : AnalyticData nu) (hnu : 0≤nu) :
    ∃ remainder : ℝ → ℝ, Tendsto remainder atTop (𝓝 0) ∧
      ∀ H : ℝ, 0<H → ∀ selection : Row d H → Column d H,
      (actualMinor d H selection).det ≠ 0 →
      Real.log ‖(actualMinor d H selection).det‖ / ((actualRowCount d H:ℝ)*H) ≤
        (nu/d.F0 + 2*Real.log 2/d.v0 + 100*(d.K:ℝ)/d.w0 +
          (Real.log 4 + Real.log (2*(d.K:ℝ)) + nu + Real.log (200*(d.K:ℝ)))/d.wstar) +
        remainder H + max (-(Real.log 2/4*d.eta^2*(actualRowCount d H:ℝ)/
          (H*(lowIndexCount d H:ℝ)))) (-nu*(d.A*(1-d.eta)-actualMean d H)) := by sorry

end PiNormality.PaperAnalysis

-- Prove2me | Theorems.hex_52.hex_08.Thm_NullConeJT_ads_null_stationarity_equations
-- name    : NullConeJT.ads_null_stationarity_equations
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T05:43:25.98319+00:00
-- url     : https://prove2.me/theorems/5208b4d2-8c3b-58fe-9041-ed48038ce479
-- title:
--   JT gravity §2.1 — Null variations of the first-order action
-- statement:
--   On an open patch of the displayed AdS$_2$ chart, use the exact first-order JT action with fixed boundary contribution under the stated compact interior variations. Write $A=L/\cos\sigma$, $Y=Y_0+Y_1$, and $D_+=\partial_\tau+\partial_\sigma$. The spin variation along $\chi(\mathrm d\tau-\mathrm d\sigma)$ gives $D_+\Phi+A Y=0$. Applying the same perturbation to both coframe legs preserves their area form and gives $D_+Y-\tan\sigma\,Y=(D_+\varphi)^2/A$.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, §2.1, Eqs. (2.2) and (2.5). https://arxiv.org/html/2611.34924v1#S2.E5

import Definitions.hex_24.hex_b0.Def_NullConeJTDilatonVariation
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Prod

open Filter Function MeasureTheory Set NullConeJT
open scoped ContDiff Topology

theorem NullConeJT.ads_null_stationarity_equations (D : Set Point) (L : ℝ) (spin : OneForm)
    (m : Fin 3 → Point → ℝ) (φ : Point → ℝ) (boundary : ℝ)
    (stationary : JTAdsNullStationary D L spin m φ boundary) :
    ∀ p ∈ D,
      rightDerivative (m 2) p + adsScale L p * nullAuxiliary m p = 0 ∧
      rightDerivative (nullAuxiliary m) p - Real.tan p.2 * nullAuxiliary m p =
        (rightDerivative φ p) ^ 2 / adsScale L p := by sorry

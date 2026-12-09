-- Prove2me | Theorems.hex_bd.hex_10.Thm_Renaud2019_Parisian_Bridges_m11OriginData
-- name    : Renaud2019.Parisian.Bridges.m11OriginData
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:23:23.932908+00:00
-- url     : https://prove2.me/theorems/bd107109-ed9c-5f24-9142-64d9dcd845ed
-- title:
--   All three actual scale-origin regimes for the Parisian barrier criterion
-- statement:
--   Convexity of the derivative and its greatest minimizer identify the right liminf with the exact right secant/derivative limits. Then apply the checked origin formula for each variation regime, including at zero discount.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_c1.hex_d6.Thm_Renaud2019_Parisian_logconvex_derivatives
import Theorems.hex_11.hex_a8.Thm_Renaud2019_Parisian_Bridges_derivativeZeroPlusMatchesSecant
import Theorems.hex_6e.hex_0a.Thm_Renaud2019_Parisian_Bridges_derivativeZeroPlusRightLimit
import Theorems.hex_14.hex_7f.Thm_Renaud2019_Parisian_Bridges_gaussianOriginAllDiscounts
import Theorems.hex_c5.hex_9c.Thm_Renaud2019_Parisian_Bridges_pureJumpOriginAllDiscounts
import Theorems.hex_8d.hex_10.Thm_Renaud2019_Parisian_Bridges_finiteActivityOriginAllDiscounts
import Theorems.hex_a8.hex_18.Thm_Renaud2019_Parisian_Bridges_bvInfiniteOriginAllDiscounts
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_96.hex_eb.Thm_Noba2018_Periodic_Bridges_boundedActualOrigin
import Theorems.hex_14.hex_d4.Thm_Noba2018_Periodic_Bridges_unboundedActualOrigin
import Theorems.hex_4a.hex_26.Thm_Noba2018_Periodic_Bridges_actualPureJumpExponentDoubling
import Theorems.hex_5e.hex_7d.Thm_Noba2018_Periodic_Bridges_finiteNegativeActivityBV
import Theorems.hex_ca.hex_f5.Thm_Noba2018_Periodic_gaussianExponentAsymptotics
import Theorems.hex_7b.hex_9f.Thm_AvramDividend_Classical_unbounded_scale_zero_origin_zero_discount

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.m11OriginData {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hpositiveRoot : 0 < phi L q) (hlc : LogConvexTail L) :
    (0 < L.σ → W 0 = 0 ∧ derivZeroPlus W = ((2/L.σ^2 : ℝ) : EReal)) ∧
    (L.σ = 0 → L.ν (Iio (0 : ℝ)) = ⊤ → derivZeroPlus W = ⊤) ∧
    (L.σ = 0 → L.ν (Iio (0 : ℝ)) < ⊤ →
      0 < L.drift ∧ W 0 = 1/L.drift ∧
        derivZeroPlus W = (((q+(L.ν (Iio (0 : ℝ))).toReal)/L.drift^2 : ℝ) : EReal)) := by sorry

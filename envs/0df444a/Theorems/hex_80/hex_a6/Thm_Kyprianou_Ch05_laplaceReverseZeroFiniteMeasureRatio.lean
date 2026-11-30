-- Prove2me | Theorems.hex_80.hex_a6.Thm_Kyprianou_Ch05_laplaceReverseZeroFiniteMeasureRatio
-- name    : Kyprianou.Ch05.laplaceReverseZeroFiniteMeasureRatio
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:56:37.636506+00:00
-- url     : https://prove2.me/theorems/80a62fdb-0f10-5803-8918-6c167a696ab6
-- title:
--   Abelian Laplace ratio at zero for a finite measure
-- statement:
--   For a finite measure with a regularly varying cumulative function at zero, its scaled Laplace to cumulative ratio converges to Gamma(1+rho).
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.NormNum
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Theorems.hex_c8.hex_04.Thm_Kyprianou_Ch05_cumulativeMonotoneReal
import Theorems.hex_52.hex_b1.Thm_Kyprianou_Ch05_boundedCumulativeGlobalDoubling
import Theorems.hex_0f.hex_10.Thm_Kyprianou_Ch05_globalCumulativeRatioEnvelope
import Theorems.hex_59.hex_d0.Thm_Kyprianou_Ch05_laplacePolynomialEnvelopeIntegrable
import Theorems.hex_06.hex_56.Thm_Kyprianou_Ch05_laplaceCumulativeRatioLimit
import Theorems.hex_b6.hex_4a.Thm_Kyprianou_Ch05_laplaceScaledCumulativeRatio
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.laplaceReverseZeroFiniteMeasureRatio (U : Measure Real) (rho : Real) (hrho : 0 ≤ rho)
    (hs : U (Iio 0) = 0) (hfin : U univ < ⊤)
    (hpos : ∀ᶠ x in nhdsWithin (0:Real) (Ioi 0), 0 < (U (Icc 0 x)).toReal)
    (hRatio : ∀ y : Real, 0 < y →
      Tendsto (fun x => (U (Icc 0 (x*y))).toReal/(U (Icc 0 x)).toReal)
        (nhdsWithin (0:Real) (Ioi 0)) (nhds (y^rho))) :
    Tendsto (fun x : Real => (positiveLaplace U (1/x)).toReal/(U (Icc 0 x)).toReal)
      (nhdsWithin (0:Real) (Ioi 0)) (nhds (Real.Gamma (1+rho))) := by sorry

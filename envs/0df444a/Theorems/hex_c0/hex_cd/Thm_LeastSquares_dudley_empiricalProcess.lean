-- Prove2me | Theorems.hex_c0.hex_cd.Thm_LeastSquares_dudley_empiricalProcess
-- name    : LeastSquares.dudley_empiricalProcess
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:45:04.198746+00:00
-- url     : https://prove2.me/theorems/c0cd0e6f-1c2a-5212-a563-689061154fad
-- title:
--   Least Squares: dudley empirical Process
-- statement:
--   Dudley's bound for the empirical process:
--   E[sup_{g ∈ G} Z_g] ≤ (12√2)/√n · ∫₀^D √(log N(ε, G_x)) dε.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L957-L1113
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L957-L1113

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}

theorem LeastSquares.dudley_empiricalProcess (n : ℕ) (hn : 0 < n) (x : Fin n → X)
    (G : Set (X → ℝ))
    (hG_tb : TotallyBounded (empiricalMetricImage n x '' G))
    (D : ℝ) (hD : 0 < D)
    (hdiam : Metric.diam (empiricalMetricImage n x '' G) ≤ D)
    -- Base point hypotheses
    (g₀ : X → ℝ) (hg₀ : g₀ ∈ G) (hcenter : ∀ i, g₀ (x i) = 0)
    -- Entropy finiteness
    (hfinite : entropyIntegralENNReal (empiricalMetricImage n x '' G) D ≠ ⊤)
    -- Continuity in index
    (hcont : ∀ w, Continuous (fun (v : ↥(empiricalMetricImage n x '' G)) =>
      innerProductProcess n v.1 w)) :
    ∫ w, ⨆ g ∈ G, empiricalProcess n x g w ∂(stdGaussianPi n) ≤
    (12 * Real.sqrt 2) * (1 / Real.sqrt n) * entropyIntegral (empiricalMetricImage n x '' G) D := by sorry

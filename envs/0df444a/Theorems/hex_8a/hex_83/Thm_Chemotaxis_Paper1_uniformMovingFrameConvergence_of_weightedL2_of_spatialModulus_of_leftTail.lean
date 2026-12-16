-- Prove2me | Theorems.hex_8a.hex_83.Thm_Chemotaxis_Paper1_uniformMovingFrameConvergence_of_weightedL2_of_spatialModulus_of_leftTail
-- name    : Chemotaxis.Paper1.uniformMovingFrameConvergence_of_weightedL2_of_spatialModulus_of_leftTail
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:37:01.317272+00:00
-- url     : https://prove2.me/theorems/8a836101-c64a-5aa6-aa6c-28ef5f33d9eb
-- title:
--   Conditional uniform convergence to a translating profile
-- statement:
--   Let $u(t,x)$ be real valued for real time $t$ and position $x$, and let $U$ be a real-valued profile on $\mathbb R$. Fix a speed $c\ge 0$ and a weight parameter $\eta>0$, and write $E(t,x)=u(t,x)-U(x-ct)$ for the error at position $x$. Assume that $x\mapsto e^{2\eta x}|E(t,x)|^2$ is Lebesgue integrable on $\mathbb R$ for all sufficiently large $t$ and that its integral tends to zero as $t\to+\infty$. Assume also that for every $\varepsilon>0$ there are $\delta>0$ and $T\in\mathbb R$ such that $|E(t,x)-E(t,y)|<\varepsilon$ for all $t\ge T$ and all real $x,y$ with $|x-y|<\delta$. Finally, assume that for every $\varepsilon>0$ there are $R,T\in\mathbb R$ such that $|E(t,x)|<\varepsilon$ for all $t\ge T$ and all real $x$ with $x-ct\le -R$. Under these assumptions, convergence is uniform over the whole line.
--   $$
--   \forall\varepsilon>0\quad\exists T\in\mathbb R\quad\forall t,x\in\mathbb R\quad t\ge T\ \Longrightarrow\ |u(t,x)-U(x-ct)|<\varepsilon.
--   $$
--
--   This conditional result upgrades weighted $L^2$ convergence to uniform convergence. The spatial modulus supplies local control at late times, while the left-tail hypothesis supplies control where the right-growing exponential weight is small.
-- source:
--   Chemotaxis/Paper1/WaveStabilityUpgrade.lean, lines 58-181, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Definitions.hex_42.hex_c8.Def_Chemotaxis_Paper1_WaveStabilityUpgrade
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory
open Chemotaxis
open Chemotaxis.Paper1

theorem Chemotaxis.Paper1.uniformMovingFrameConvergence_of_weightedL2_of_spatialModulus_of_leftTail
    {η c : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hη : 0 < η) (hc : 0 ≤ c)
    (henergy_int : EventuallyIntegrableMovingFrameEnergy η c u U)
    (hweighted : WeightedL2MovingFrameConvergence η c u U)
    (hmod : EventuallyUniformMovingFrameSpatialModulus c u U)
    (hleft : UniformMovingFrameLeftTailConvergence c u U) :
    UniformMovingFrameConvergence c u U := by sorry

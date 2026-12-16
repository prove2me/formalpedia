-- Prove2me | Theorems.hex_86.hex_bd.Thm_Chemotaxis_Paper3_intervalDomainM_entropySlope_le_strongMCoefficient
-- name    : Chemotaxis.Paper3.intervalDomainM_entropySlope_le_strongMCoefficient
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:25:47.389262+00:00
-- url     : https://prove2.me/theorems/86bd49bd-bb60-5a14-a538-f38ad4d5debf
-- title:
--   Conditional entropy slope bound for nonlinear chemotaxis on the unit interval
-- statement:
--   Let $N$ be the positive integer dimension parameter of the model, and take the spatial domain to be the unit interval $[0,1]$. Let $\alpha,\gamma,m,\mu,\nu,a,b,\beta,\chi_0$ be real parameters with $\alpha,\gamma,m,\mu,\nu>0$ and $a,b,\beta\geq 0$. Here $\alpha$ is the logistic exponent, $\gamma$ is the chemical production exponent, $m$ is the density exponent in the chemotactic flux, $\mu$ and $\nu$ are the chemical removal and production coefficients, $a$ and $b$ are the logistic growth and damping coefficients, $\beta$ is the sensitivity attenuation exponent, and $\chi_0$ is the chemotactic coefficient, with no sign restriction imposed on it. The bound is conditional on $m\geq 1$ and $2\gamma\leq\alpha+1$.
--
--   Let $T>0$ and let $u$ and $v$ be real-valued functions of real time and position $x\in[0,1]$, representing the population density and chemical concentration. Assume that for every $s\in(0,T)$ both spatial profiles are twice continuously differentiable on $(0,1)$ and that $u(s,x)>0$ and $v(s,x)\geq 0$ for every $x\in[0,1]$. At each fixed $x\in[0,1]$, both functions have continuous time derivatives on $(0,T)$, and the time derivative of $u$ is jointly continuous on $(0,T)\times(0,1)$. For every $s\in(0,T)$ and $x\in(0,1)$, assume the parabolic and elliptic equations
--   $$
--   \begin{aligned}
--   \partial_s u &= \partial_{xx}u-\chi_0\partial_x\!\left(\frac{u^m\partial_x v}{(1+v)^\beta}\right)+u(a-bu^\alpha),\\
--   0 &= \partial_{xx}v-\mu v+\nu u^\gamma.
--   \end{aligned}
--   $$
--   Here $\partial_s$ denotes time differentiation and $\partial_x$ and $\partial_{xx}$ denote first and second spatial differentiation. At every such time, both functions satisfy homogeneous Neumann conditions, meaning that their right spatial derivatives at $0$ and their left spatial derivatives at $1$ vanish.
--
--   Fix any $t\in(0,T)$ and assume that the real constants $u_*$ and $v_*$ form a spatially homogeneous equilibrium, so that $u_*>0$, $v_*\geq 0$, $u_*(a-bu_*^\alpha)=0$, and $\mu v_*=\nu u_*^\gamma$. Define the attenuation factor $\widehat\beta=\max\{0,\min\{1,2\beta-1\}\}$ and the exponent-dependent constant
--   $$
--   C_{\alpha,\gamma}=\begin{cases}
--   (\alpha+1)^2/(4\alpha) & \text{if }\alpha<1,\\
--   1 & \text{if }\alpha\geq 1\text{ and }\gamma\leq 1,\\
--   \gamma^2/(2\gamma-1) & \text{if }\alpha\geq 1\text{ and }\gamma>1.
--   \end{cases}
--   $$
--   With the coefficient
--   $$
--   K=b-\frac{\chi_0^2\nu^2(2m-1)C_{\alpha,\gamma}\,u_*^{2\gamma-\alpha+2m-2}}{16\mu(1+\widehat\beta v_*)},
--   $$
--   the conditional estimate is
--   $$
--   \int_0^1\left[1-\left(\frac{u_*}{u(t,x)}\right)^{2m-1}\right]\partial_t u(t,x)\,dx
--   \leq -K\int_0^1\bigl(u(t,x)-u_*\bigr)\bigl(u(t,x)^\alpha-u_*^\alpha\bigr)\,dx.
--   $$
--   Both integrals are with respect to the spatial variable $x$. The bracketed weight is the derivative with respect to $z>0$ of the entropy density $\int_{u_*}^{z}[1-(u_*/r)^{2m-1}]\,dr$, where $r$ is the integration variable.
--
--   The estimate bounds the pairing of the entropy weight with the population time derivative by the equilibrium dissipation moment multiplied by $-K$. It specifies the coefficient of that moment without assuming or asserting that $K$ is positive.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMEntropyStrongDissipation.lean, lines 208-336, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8f.hex_23.Def_Chemotaxis_Paper3_EventualExponentialStability
import Definitions.hex_e1.hex_57.Def_Chemotaxis_Paper3_IntervalDomainMEntropyStrongDissipation
import Definitions.hex_f8.hex_76.Def_Chemotaxis_Paper3_LyapunovFunction
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology Interval
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.intervalDomainM_entropySlope_le_strongMCoefficient
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hm : 1 ≤ p.m)
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hrel : 2 * p.γ ≤ p.α + 1) :
    intervalDomain.integral (fun x =>
        chemotaxisEntropyIntegrand p.m uStar (u t x) *
          intervalDomain.timeDeriv u t x) ≤
      -strongMEntropyCoefficient p uStar vStar *
        chemotaxisThetaDissipation intervalDomain uStar p.α (u t) := by sorry

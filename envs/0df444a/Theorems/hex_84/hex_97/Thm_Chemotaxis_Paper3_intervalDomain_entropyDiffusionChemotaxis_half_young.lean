-- Prove2me | Theorems.hex_84.hex_97.Thm_Chemotaxis_Paper3_intervalDomain_entropyDiffusionChemotaxis_half_young
-- name    : Chemotaxis.Paper3.intervalDomain_entropyDiffusionChemotaxis_half_young
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:22:13.000247+00:00
-- url     : https://prove2.me/theorems/84974a96-6867-599d-b095-88caa2cb4d14
-- title:
--   Conditional half-dissipation estimate for the entropy cross term
-- statement:
--   Let $T>0$ and let $u$ and $v$ be the population density and chemical concentration of a classical solution on $[0,1]$. For every $s\in(0,T)$ and $x\in[0,1]$, assume $u(s,x)>0$ and $v(s,x)\ge 0$. The interior equations are $u_s=u_{xx}-\chi_0\partial_x[u^m(1+v)^{-\beta}v_x]+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$ for $x\in(0,1)$. Subscripts denote partial derivatives, and $u_x=v_x=0$ at both endpoints for every $s\in(0,T)$. The real coefficients $a,b\ge 0$ govern growth and damping, $\alpha>0$ is the damping exponent, $\mu,\nu>0$ govern chemical removal and production, $\gamma>0$ is the production exponent, $\beta\ge 0$ is the sensitivity exponent, and $\chi_0$ is the chemotactic coefficient with no sign restriction. The flux exponent $m$ is positive, and the auxiliary positive integer $N$ does not enter the estimate.
--
--   The estimate is conditional on $m=1$. Fix any $t\in(0,T)$ and any positive real reference density $u_*$, not necessarily an equilibrium. Write $u=u(t,x)$ and $v=v(t,x)$ in the integrals, where $x$ is the spatial variable. Then
--   $$
--   -u_*\int_0^1\frac{|u_x|^2}{u^2}\,dx+\chi_0u_*\int_0^1\frac{u_xv_x}{u(1+v)^\beta}\,dx
--   \le -\frac{u_*}{2}\int_0^1\frac{|u_x|^2}{u^2}\,dx+\frac{\chi_0^2u_*}{2}\int_0^1\frac{|v_x|^2}{(1+v)^{2\beta}}\,dx.
--   $$
--
--   The estimate bounds the combined diffusion and signed chemotactic contributions by retaining half of the weighted population gradient dissipation with a negative sign and placing the remaining cost in a weighted chemical gradient integral.
-- source:
--   Chemotaxis/Paper3/IntervalDomainEntropyStrong1.lean, lines 247-370, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_57.hex_db.Def_Chemotaxis_Paper2_IntervalDomainMLpEnergy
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

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology Interval
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainEnergyStep

theorem Chemotaxis.Paper3.intervalDomain_entropyDiffusionChemotaxis_half_young
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hm : p.m = 1)
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (huStar : 0 < uStar) :
    -uStar * intervalDomainLpWeightedGradientDissipation 0 u t +
        p.χ₀ * uStar *
          Chemotaxis.Paper2.IntervalDomainM.lpSignedCrossIntegralM p 0 u v t ≤
      -(uStar / 2) * intervalDomainLpWeightedGradientDissipation 0 u t +
        p.χ₀ ^ 2 * uStar / 2 *
          (∫ y in (0 : ℝ)..1,
            (deriv (intervalDomainLift (v t)) y) ^ 2 *
              (1 + intervalDomainLift (v t) y) ^ (-2 * p.β)) := by sorry

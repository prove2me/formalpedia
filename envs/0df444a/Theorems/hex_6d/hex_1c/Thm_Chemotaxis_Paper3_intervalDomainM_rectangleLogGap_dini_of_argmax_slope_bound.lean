-- Prove2me | Theorems.hex_6d.hex_1c.Thm_Chemotaxis_Paper3_intervalDomainM_rectangleLogGap_dini_of_argmax_slope_bound
-- name    : Chemotaxis.Paper3.intervalDomainM_rectangleLogGap_dini_of_argmax_slope_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:01:58.184841+00:00
-- url     : https://prove2.me/theorems/6d1cc281-63cf-5727-99b0-26bd458e29de
-- title:
--   Conditional right-hand slope bound for the clamped logarithmic gap
-- statement:
--   Let $T>0$, and let $u(t,y)$ and $v(t,y)$ denote the population density and chemical concentration of a classical solution on the unit interval $[0,1]$. For every $0<t<T$, assume $u(t,y)>0$ and $v(t,y)\ge 0$ on $[0,1]$. In the interior $0<y<1$ the equations are
--   $$
--   u_t=u_{yy}-\chi_0\partial_y\bigl(u^m(1+v)^{-\beta}v_y\bigr)+u(A-Bu^\alpha),\qquad 0=v_{yy}-\mu v+\nu u^\gamma.
--   $$
--   Subscripts denote partial derivatives in time $t$ or space $y$. The first spatial derivatives of both fields vanish at $y=0$ and $y=1$ for $0<t<T$. The real parameters $A,B\ge 0$ are the growth and damping coefficients, $\alpha>0$ is the damping exponent, $m>0$ is the density exponent in the chemotactic flux, $\beta\ge 0$ is the sensitivity exponent, $\chi_0$ is the chemotactic coefficient with no sign restriction, $\mu>0$ is the chemical decay rate, $\nu>0$ is the chemical production coefficient, and $\gamma>0$ is the production exponent. The parameter data also include a positive integer $N$, which does not enter the interval equations.
--
--   Fix a reference density $u_*>0$. Write $G(t)$ for the natural logarithm of $\max\{u_*,\max_{y\in[0,1]}u(t,y)\}$ minus that of $\min\{u_*,\min_{y\in[0,1]}u(t,y)\}$. An upper or lower choice selects either the constant $u_*$ or the value of $u$ at a fixed point of $[0,1]$. The two choices are independent. For a pair $q$, let $F_q(t)$ be the natural logarithm of its upper value minus that of its lower value. Let $a,b$ be real time endpoints with $[a,b]\subset(0,T)$, and let $g$ be a real-valued function of real time. The result is conditional on the following slope hypothesis. For every $s\in[a,b]$ and every pair $q$, if $F_q(s)=\sup_{q'}F_{q'}(s)$, where $q'$ ranges over all pairs, then $F_q'(s)\le g(s)$, with the choices in $q$ held fixed when differentiating. For every time $x\in[a,b)$ and every real $r>g(x)$, there are times $z$ arbitrarily close to $x$ from the right such that
--   $$
--   \frac{G(z)-G(x)}{z-x}<r.
--   $$
--   Here arbitrarily close from the right means that for every $\varepsilon>0$ one can choose such a $z$ with $x<z<x+\varepsilon$.
--
--   This result transfers derivative bounds at every maximizing pair to the stated right-hand difference-quotient property of the clamped logarithmic gap.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMRectangleLogGap.lean, lines 869-1028, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_45.hex_17.Def_Chemotaxis_Paper3_IntervalDomainRectangleLogGap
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
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Filter Set Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.intervalDomainM_rectangleLogGap_dini_of_argmax_slope_bound
    {p : CM2Params} {T a b uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (g : ℝ → ℝ) (huStar : 0 < uStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hab : Icc a b ⊆ Ioo (0 : ℝ) T)
    (hargmax : ∀ s ∈ Icc a b, ∀ choice : intervalRectangleGapChoice,
      intervalDomain_rectangleLogGapChoice uStar u s choice =
          sSup (intervalDomain_rectangleLogGapChoice uStar u s ''
            (Set.univ : Set intervalRectangleGapChoice)) →
        deriv (fun r => intervalDomain_rectangleLogGapChoice
            uStar u r choice) s ≤ g s) :
    ∀ x ∈ Ico a b, ∀ r : ℝ,
      g x < r →
        ∃ᶠ z in nhdsWithin x (Ioi x),
          (z - x)⁻¹ *
            (intervalDomain_rectangleLogGap uStar u z -
              intervalDomain_rectangleLogGap uStar u x) < r := by sorry

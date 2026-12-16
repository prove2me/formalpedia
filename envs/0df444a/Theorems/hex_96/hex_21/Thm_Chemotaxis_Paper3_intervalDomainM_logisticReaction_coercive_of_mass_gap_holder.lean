-- Prove2me | Theorems.hex_96.hex_21.Thm_Chemotaxis_Paper3_intervalDomainM_logisticReaction_coercive_of_mass_gap_holder
-- name    : Chemotaxis.Paper3.intervalDomainM_logisticReaction_coercive_of_mass_gap_holder
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:08:55.669326+00:00
-- url     : https://prove2.me/theorems/9621da2b-8065-52d1-871b-54fdbe7fb475
-- title:
--   Conditional coercivity of the integrated logistic reaction under a mass gap
-- statement:
--   Let $I=[0,1]$ and let $a>0$, $b>0$, and $\alpha>0$ be the linear growth coefficient, the nonlinear damping coefficient, and the logistic exponent, respectively. The positive scalar equilibrium is $u_*=(a/b)^{1/\alpha}$. Fix a positive mass lower bound $\eta$, a mass gap $d$ with $0<d<u_*$, and a Hölder constant $G\ge 0$. There exist $\varepsilon>0$ and $q>0$ such that the following conditional estimate holds for every continuous real-valued profile $f$ on $I$. Assume $0\le f(x)\le u_*+\varepsilon$ for every $x\in I$, $\eta\le \int_0^1 f(x)\,dx\le u_*-d$, and $|f(x)-f(y)|\le G|x-y|^{1/2}$ for every $x,y\in I$. Then
--   $$
--   \int_0^1 f(x)\bigl(a-bf(x)^\alpha\bigr)\,dx\ge q.
--   $$
--   Here $x$ and $y$ are spatial coordinates, $\varepsilon$ is the permitted pointwise overshoot, and $q$ is independent of the admissible profile. No endpoint derivative condition is imposed on $f$.
--
--   The estimate provides a uniform positive lower bound for the reaction contribution to the mass balance on this class of profiles.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMNegativeSensitivity.lean, lines 612-794, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c6.hex_af.Def_Chemotaxis_Paper3_IntervalDomainTailReactionCoercivity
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
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper3.intervalDomainM_logisticReaction_coercive_of_mass_gap_holder
    (p : CM2Params) (ha : 0 < p.a) (hb : 0 < p.b)
    {eta d G : ℝ} (heta : 0 < eta) (hd : 0 < d)
    (hdc : d < (positiveEquilibrium p ⟨ha, hb⟩).1) (hG : 0 ≤ G) :
    ∃ eps > 0, ∃ q > 0,
      ∀ f : C(intervalDomainPoint, ℝ),
        (∀ x, 0 ≤ f x) →
        (∀ x, f x ≤ (positiveEquilibrium p ⟨ha, hb⟩).1 + eps) →
        eta ≤ intervalDomain.integral f →
        intervalDomain.integral f ≤ (positiveEquilibrium p ⟨ha, hb⟩).1 - d →
        (∀ x y, |f x - f y| ≤ G * |x.1 - y.1| ^ ((1 : ℝ) / 2)) →
        q ≤ intervalDomain.integral
          (fun x => intervalDomainLogisticReaction p (f x)) := by sorry

-- Prove2me | Theorems.hex_91.hex_78.Thm_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalBootstrap_critical_target_lp_energy_damping_of_bound
-- name    : Chemotaxis.Paper2.IntervalDomainTheorem13CriticalBootstrap.critical_target_lp_energy_damping_of_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:22:20.879519+00:00
-- url     : https://prove2.me/theorems/9178eb75-7c12-5a28-ac95-c54decbf1d01
-- title:
--   Conditional damped differential inequality for the $L^P$ energy of a chemotaxis system on the unit interval
-- statement:
--   Let $\chi_0\in\mathbb R$, $\alpha,\gamma,m,\mu,\nu>0$, $a,b\ge 0$ and $\beta\ge 0$ be parameters.
--
--   On the unit interval $[0,1]$ consider the system for a density $u$ and a signal concentration $v$
--
--   $$
--   u_t=u_{xx}-\chi_0\,\partial_x\!\Big(\frac{u^{m}\,v_x}{(1+v)^{\beta}}\Big)+u\,(a-b\,u^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma},
--   $$
--
--   with homogeneous Neumann conditions at $x=0$ and $x=1$. Here $\chi_0$ is the chemotactic sensitivity, $m$ the exponent of the density in the flux, $\beta$ the saturation exponent of the signal, $a$ and $b$ the growth and crowding rates, $\alpha$ the crowding exponent, $\mu$ the signal decay rate, $\nu$ the signal production rate and $\gamma$ the production exponent.
--
--   For $T>0$, a pair $(u,v)$ of real functions on $(0,T)\times[0,1]$ is called a positive classical solution on $(0,T)$ if the following hold.
--
--   1. $u(t,x)>0$ and $v(t,x)\ge 0$ for all $t\in(0,T)$ and $x\in[0,1]$.
--
--   2. For each $t\in(0,T)$ the functions $u(t,\cdot)$ and $v(t,\cdot)$ are twice continuously differentiable on $[0,1]$. For each $x\in[0,1]$ the functions $t\mapsto u(t,x)$ and $t\mapsto v(t,x)$ are differentiable on $(0,T)$ with continuous derivatives. The functions $u$, $v$, $u_t$ and $v_t$ are jointly continuous on $(0,T)\times[0,1]$.
--
--   3. The two equations above hold for all $t\in(0,T)$ and $x\in(0,1)$.
--
--   4. For each $t\in(0,T)$ the one-sided derivatives satisfy $u_x(t,0)=u_x(t,1)=0$ and $v_x(t,0)=v_x(t,1)=0$.
--
--   Let $(u,v)$ be a positive classical solution on $(0,T)$ and write
--   $$
--   E(t)=\int_0^1u(t,x)^{P}\,dx,\qquad t\in(0,T),
--   $$
--   for the $L^P$ energy, where $P>1$. Let $p_0\in(0,P]$ be a lower exponent with $\alpha<2p_0$, let $C_0\in\mathbb R$, and let $\varepsilon,K_c$ be real numbers with $\varepsilon<P-1$ and $K_c\ge0$. Assume the following for every $t\in(0,T)$.
--
--   1. (Low-exponent bound) $\displaystyle\int_0^1u(t,x)^{p_0}\,dx\le C_0$.
--
--   2. (Cross-term bound)
--   $$
--   \chi_0\,(P-1)\int_0^1\frac{u^{P+m-2}\,u_x\,v_x}{(1+v)^{\beta}}\,dx\le \varepsilon\int_0^1u^{P-2}\,u_x^{2}\,dx+K_c\int_0^1u^{P+\alpha}\,dx,
--   $$
--   with the integrands evaluated at $(t,x)$.
--
--   Define the constant $D$ from the data $a,\alpha,P,p_0,C_0,\varepsilon,K_c$ in the following steps. Put $K=K_c+1$ and $\varepsilon_1=2(P-1-\varepsilon)/(K\,P^{2})$. Put $M_0=\max\{C_0,0\}$, $\theta=(P-p_0)/P$, $\lambda=(P+\alpha-p_0)/P$, $\eta=(\theta+\lambda)/2$, which satisfies $\eta<1$ because $\alpha<2p_0$, and
--   $$
--   c=2M_0+2\sqrt{M_0^{2}/\varepsilon_1},\qquad B=\max\Big\{1,\,(4c+1)^{1/(1-\eta)}\Big\},\qquad C_\varepsilon=M_0\,B^{\lambda}.
--   $$
--   Put
--   $$
--   K_0=\frac{\alpha}{P+\alpha}\left(\frac{a+1}{\big(\tfrac{P+\alpha}{P}\big)^{P/(P+\alpha)}}\right)^{(P+\alpha)/\alpha},\qquad D=\max\{0,\,K\,C_\varepsilon+K_0\}.
--   $$
--
--   Then $D\ge0$ and for every $t\in(0,T)$
--   $$
--   \frac1P\,E'(t)+E(t)\le D,
--   $$
--   where $E'(t)$ is the time derivative of $E$ at $t$.
--
--   The result is a damped differential inequality for the $L^P$ energy with a remainder $D$ that depends only on the parameters, on $P$, $p_0$, $C_0$, $\varepsilon$ and $K_c$, and not on $T$ or on the particular solution. It is conditional on the low-exponent bound and on the cross-term bound, which are assumed at every time in $(0,T)$ and are not derived here.
-- source:
--   Chemotaxis/Paper2/IntervalDomainTheorem13CriticalBootstrap.lean, lines 474-579, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_57.hex_db.Def_Chemotaxis_Paper2_IntervalDomainMLpEnergy
import Definitions.hex_48.hex_23.Def_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalBootstrap
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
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
import Mathlib.Analysis.InnerProductSpace.NormPow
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
import Mathlib.Topology.Algebra.Order.LiminfLimsup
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

open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalBootstrap
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction
open Chemotaxis.Paper2.IntervalDomainTheorem13StrictBoundedness
open Chemotaxis.IntervalDomainExistence
open Chemotaxis.IntervalDomainExistence.MoserAgmonInequality

theorem Chemotaxis.Paper2.IntervalDomainTheorem13CriticalBootstrap.critical_target_lp_energy_damping_of_bound
    {p : CM2Params} {T p0 P epsCross Kcross C0 : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hP : 1 < P) (hp0 : 0 < p0) (hp0P : p0 ≤ P)
    (halpha2 : p.α < 2 * p0)
    (hseed : ∀ t, 0 < t → t < T →
      intervalDomainM.integral (fun x => (u t x) ^ p0) ≤ C0)
    (hepsGap : epsCross < P - 1)
    (hKcross : 0 ≤ Kcross)
    (hcross : ∀ t, 0 < t → t < T →
      p.χ₀ * (P - 1) * lpSignedCrossIntegralM p P u v t ≤
        epsCross * intervalDomainLpWeightedGradientDissipation P u t +
          Kcross * intervalDomain.integral
            (fun x => (u t x) ^ (P + p.α))) :
    0 ≤ criticalTargetDampingConstant p p0 P epsCross Kcross C0 ∧
      ∀ t, 0 < t → t < T →
      (1 / P) * deriv (fun τ => intervalDomainLpEnergy P u τ) t +
        intervalDomainLpEnergy P u t ≤
          criticalTargetDampingConstant p p0 P epsCross Kcross C0 := by sorry

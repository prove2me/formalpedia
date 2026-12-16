-- Prove2me | Theorems.hex_d8.hex_13.Thm_Chemotaxis_Paper3_intervalDomain_actualLinear_boundary_min_point_right
-- name    : Chemotaxis.Paper3.intervalDomain_actualLinear_boundary_min_point_right
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:10:57.464379+00:00
-- url     : https://prove2.me/theorems/d813c5b8-7c2f-5931-9b68-8ef07007c19e
-- title:
--   Conditional logistic lower bound at a right endpoint minimum
-- statement:
--   Let $T>0$ and let $u$ and $v$ be a classical population density and chemical concentration on the unit interval $[0,1]$ for times $0<s<T$. On the closed interval, $u>0$ and $v\ge 0$. In the interior $(0,1)$, the density equation has unit diffusion, the divergence of the model chemotactic flux multiplied by $-\chi_0$, and the logistic reaction $u(a-bu^\alpha)$. The chemical equation is $0=v_{xx}-\mu v+\nu u^\gamma$, where $x$ is the spatial coordinate and $v_{xx}$ is the second spatial derivative. Both normal derivatives vanish at $x=0$ and $x=1$. The growth and damping coefficients are $a,b\ge 0$, the logistic and production exponents are $\alpha,\gamma>0$, and the chemical decay and production coefficients are $\mu,\nu>0$. The dimension parameter $N$ is a positive integer and the model exponent satisfies $m>0$, with no additional restriction on either parameter. Assume that the chemotactic coefficient satisfies $\chi_0\ge 0$ and the sensitivity exponent satisfies $\beta\ge 1$.
--
--   Fix a time $t$ with $0<t<T$. The estimate is conditional on $u(t,1)\le u(t,y)$ for every interior point $y\in(0,1)$. Let $\ell$ denote the parameter-dependent linear chemotactic loss coefficient in the scalar comparison law. Its explicit value is not supplied.
--
--   $$
--   (a-\ell)u(t,1)-b\,u(t,1)^{1+\alpha}
--   \le \left.\frac{d}{ds}u(s,1)\right|_{s=t}.
--   $$
--
--   The precise role is to bound the time derivative of the density at the fixed right endpoint from below by the scalar logistic reaction with linear growth reduced by $\ell$, whenever the right endpoint value is no greater than any interior value at the specified time.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistenceActualLinearBoundaryRight.lean, lines 9-177, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_46.hex_9a.Def_Chemotaxis_Paper3_IntervalDomainPersistenceActualLinearMinPoint
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Set Filter Topology
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.intervalDomain_actualLinear_boundary_min_point_right
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hχ0 : 0 ≤ p.χ₀) (hβ : 1 ≤ p.β)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hminlift : ∀ y ∈ Set.Ioo (0 : ℝ) 1, intervalDomainLift (u t) 1 ≤ intervalDomainLift (u t) y) :
    actualLinearLogisticRhs p (intervalDomainLift (u t) 1) ≤
      deriv (fun r => intervalDomainLift (u r) 1) t := by sorry

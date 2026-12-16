-- Prove2me | Theorems.hex_85.hex_67.Thm_Chemotaxis_Paper2_intervalDomain_lp_crossControl_of_regularity
-- name    : Chemotaxis.Paper2.intervalDomain_lp_crossControl_of_regularity
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:15:14.313774+00:00
-- url     : https://prove2.me/theorems/85674889-9198-5bfe-a618-91ba888cd3e7
-- title:
--   Cross-diffusion control of the chemotactic contribution to the population energy
-- statement:
--   Let $T>0$ and let $u$ and $v$ be a classical population density and chemical concentration on $[0,1]$ for times $0<t<T$. Assume $u>0$ and $v\geq 0$ on the closed interval and $u_x=v_x=0$ at both endpoints. In the interior the equations are $u_t=u_{xx}-\chi_0\partial_x J+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. Here $J$ is the chemotactic flux with sensitivity factor $(1+v)^{-\beta}$ for $\beta\geq 0$, $\chi_0$ is its real coupling coefficient, $a\geq 0$ is the growth rate, $b\geq 0$ is the damping coefficient, $\alpha>0$ is the damping exponent, $\mu>0$ and $\nu>0$ are the chemical decay and production coefficients, and $\gamma>0$ is the production exponent. The model parameter set also includes a positive integer $N$ and a positive real parameter $m$.
--
--   For a real energy exponent $p>1$ and any time $0<t<T$, let $\mathcal C_p(t)$ denote the cross-diffusion energy term of the profiles $u(t,\cdot)$ and $v(t,\cdot)$. The spatial divergence $\partial_x J$ paired with the population test weight $u^{p-1}$ satisfies
--
--   $$
--   -\chi_0\int_0^1 u(t,x)^{p-1}\partial_x J(t,x)\,dx\leq |\chi_0|(p-1)\mathcal C_p(t).
--   $$
--
--   This is a one-sided upper bound on the signed chemotactic contribution to the weighted population energy balance. The multiplier on the cross-diffusion term involves the magnitude of the coupling coefficient and does not require a sign assumption on $\chi_0$.
-- source:
--   Chemotaxis/Paper2/IntervalDomainLpEnergyCriteria.lean, lines 723-945, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_ef.hex_8a.Def_Chemotaxis_Paper2_IntervalDomainEnergyStep
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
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
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainEnergyStep

theorem Chemotaxis.Paper2.intervalDomain_lp_crossControl_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hpExp : 1 < pExp)
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    -params.χ₀ * intervalDomainLpChemotaxisIntegral params pExp u v t ≤
      (|params.χ₀| * (pExp - 1)) *
        intervalDomain.crossDiffusionEnergyTerm params pExp (u t) (v t) := by sorry

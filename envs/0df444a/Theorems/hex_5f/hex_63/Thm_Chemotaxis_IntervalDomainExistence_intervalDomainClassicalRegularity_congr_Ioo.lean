-- Prove2me | Theorems.hex_5f.hex_63.Thm_Chemotaxis_IntervalDomainExistence_intervalDomainClassicalRegularity_congr_Ioo
-- name    : Chemotaxis.IntervalDomainExistence.intervalDomainClassicalRegularity_congr_Ioo
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:31.993114+00:00
-- url     : https://prove2.me/theorems/5f63f327-97f5-5178-9cb2-b0991f020a0f
-- title:
--   Conditional transfer of classical regularity under agreement at interior times
-- statement:
--   Let $T\in\mathbb R$ be a time horizon, and let $(u,v)$ and $(U,V)$ be pairs of real-valued density and chemical fields on $\mathbb R\times[0,1]$. Write $\mathcal R_T$ for the unit-interval classical regularity requirement. Its specified spatial and temporal requirements include the following.
--
--   1. At every time $0<t<T$, both spatial profiles are twice continuously differentiable on $(0,1)$.
--   2. At every fixed spatial point $x\in[0,1]$, including the endpoints, both time profiles are differentiable on $(0,T)$ with continuous time derivatives there.
--
--   Assume $\mathcal R_T(U,V)$. For each $t$ with $0<t<T$, assume $u(t,\cdot)=U(t,\cdot)$ and $v(t,\cdot)=V(t,\cdot)$ as functions on the entire closed spatial interval. The conditional conclusion is
--
--   $$
--   \mathcal R_T(u,v).
--   $$
--
--   The result permits replacement of either field by one that agrees at all interior times without changing the classical regularity assertion. No equality at times outside $(0,T)$ is required, and no boundary condition is asserted.
-- source:
--   Chemotaxis/PDE/Interval/IntervalDomainExistence.lean, lines 1787-1916, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open Chemotaxis.Paper2 Chemotaxis.IntervalDomain
open Chemotaxis

theorem Chemotaxis.IntervalDomainExistence.intervalDomainClassicalRegularity_congr_Ioo
    {T : ℝ} {u v U V : ℝ → intervalDomainPoint → ℝ}
    (hreg : intervalDomainClassicalRegularity T U V)
    (hEq : ∀ t, 0 < t → t < T → u t = U t)
    (hEqV : ∀ t, 0 < t → t < T → v t = V t) :
    intervalDomainClassicalRegularity T u v := by sorry

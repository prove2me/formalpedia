-- Prove2me | Theorems.hex_cd.hex_15.Thm_Chemotaxis_Paper3_exists_paper3UxxPhysicalRepGeneralM_continuousOn_strictSlab
-- name    : Chemotaxis.Paper3.exists_paper3UxxPhysicalRepGeneralM_continuousOn_strictSlab
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:15:06.882621+00:00
-- url     : https://prove2.me/theorems/cd1509d0-94d0-5a95-acda-fb953d5de0d9
-- title:
--   Conditional continuous extension of the second spatial derivative to a closed unit-interval slab
-- statement:
--   Let $T>0$ be the time horizon and let $u(t,x)$ and $v(t,x)$ be the population density and chemical concentration of a classical solution on the unit interval up to time $T$, with $u(t,x)>0$ and $v(t,x)\ge0$ for all $0<t<T$ and all $x\in[0,1]$. Let $N$ be the positive integer dimension parameter of the model, with the spatial domain here fixed to the unit interval. In the interior the system has unit diffusion coefficients and satisfies $\partial_t u=\partial_{xx}u-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}\partial_x v\bigr)+u(A-Bu^\alpha)$ and $0=\partial_{xx}v-\mu v+\nu u^\gamma$. Here $m>0$ is the flux exponent, $\chi_0$ is the real sensitivity coefficient with no sign restriction, and $\beta\ge0$ is the sensitivity decay exponent. The growth and damping coefficients satisfy $A,B\ge0$, the reaction exponent satisfies $\alpha>0$, and the chemical decay rate, production coefficient, and production exponent satisfy $\mu,\nu,\gamma>0$, respectively. Both fields have zero normal derivative at $x=0$ and $x=1$ for $0<t<T$.
--
--   Choose real time endpoints $a,b$ satisfying $0<a\le b<T$, and let $S=[a,b]\times[0,1]$ be the closed space–time slab. Conditional on the stated classical solution and slab restrictions, there exists a real-valued function $F$ of two real variables with the following properties.
--
--   1. The restriction of $F$ to $S$ is jointly continuous in time $t$ and position $x$.
--   2. For every $t\in[a,b]$ and every $x\in(0,1)$, $F$ agrees with the ordinary second spatial derivative of the density profile at that time, denoted by $\partial_{xx}u(t,x)$.
--   $$F(t,x)=\partial_{xx}u(t,x)\qquad\text{for all }(t,x)\in[a,b]\times(0,1).$$
--
--   The result provides a jointly continuous representative of the interior second spatial derivative up to both spatial endpoints on each such slab. It does not assert continuity outside the slab or at the initial or terminal time of the solution interval.
-- source:
--   Chemotaxis/Paper3/IntervalDomainStrongTimeContinuityGeneralM.lean, lines 19-158, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_8c.hex_f5.Def_Chemotaxis_Paper2_IntervalChiNegH1EnergyIdentity
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalChiNegH1EnergyIdentity

theorem Chemotaxis.Paper3.exists_paper3UxxPhysicalRepGeneralM_continuousOn_strictSlab
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ}
    {T a b : ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b < T) :
    ∃ F : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry F)
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Set.Icc a b, ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        F t x = liftDeriv2 u t x := by sorry

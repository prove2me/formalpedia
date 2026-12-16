-- Prove2me | Theorems.hex_50.hex_d3.Thm_Chemotaxis_Paper3_intervalDomainM_minimal_argmax_uniform_strict_slope
-- name    : Chemotaxis.Paper3.intervalDomainM_minimal_argmax_uniform_strict_slope
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:22:30.395028+00:00
-- url     : https://prove2.me/theorems/50d3ebff-ab09-5f9d-bd79-5543caf62e8f
-- title:
--   Conditional uniform decay at a spatial maximum under repulsive chemotaxis
-- statement:
--   Let $u$ denote the population density and $v$ the chemical concentration in a classical solution on the unit interval $[0,1]$ over a time horizon $T>0$. For every $0<s<T$, the solution has $u(s,\cdot)>0$ and $v(s,\cdot)\ge 0$ on the closed interval. In the interior $(0,1)$ it satisfies $u_s=u_{yy}-\chi_0\partial_y\bigl(u^m(1+v)^{-\beta}v_y\bigr)+u(a-bu^\alpha)$ and $0=v_{yy}-\mu v+\nu u^\gamma$, where $s$ is time, $y$ is position, and subscripts denote partial derivatives. Both spatial derivatives $u_y$ and $v_y$ vanish at $y=0,1$. The model parameters include a positive integer dimension parameter $N$, the positive exponents $\alpha$, $\gamma$, and $m$ for the reaction, signal production, and population factor in the flux, respectively, the positive signal decay and production coefficients $\mu$ and $\nu$, and the nonnegative signal sensitivity exponent $\beta$. The spatial domain here is fixed independently of $N$. Set the reaction coefficients $a=b=0$ and assume the chemotactic coefficient satisfies $\chi_0<0$.
--
--   Fix $0<t<T$, a reference density $u_*>0$, an excess threshold $d>0$, and a real upper bound $B$. Assume $\int_0^1 u(t,y)\,dy=u_*$. For any $x\in[0,1]$ satisfying $u(t,y)\le u(t,x)$ for every $y\in[0,1]$ and $u_*+d\le u(t,x)\le B$, the conditional estimate is
--   $$
--   \partial_t u(t,x)\le -(-\chi_0)(u_*+d)^m\left(1+\frac{\nu B^\gamma}{\mu}\right)^{-\beta}\mu G.
--   $$
--   Here $G$ is the prescribed unit interval signal gap constant for the model parameters, reference density $u_*$, and excess threshold $d$. The derivative is taken in time with $x$ fixed.
--
--   This estimate gives a uniform strictly negative upper bound on the instantaneous time derivative at every spatial maximizer satisfying the stated mass and height constraints, including a maximizer at either endpoint.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMMinimalChiNonposConvergence.lean, lines 342-511, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_15.hex_3b.Def_Chemotaxis_Paper3_IntervalDomainMMinimalChiNonposConvergence
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.PDE
open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2

theorem Chemotaxis.Paper3.intervalDomainM_minimal_argmax_uniform_strict_slope
    {p : CM2Params} {T t uStar d B : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    {x : intervalDomainPoint}
    (ha : p.a = 0) (hb : p.b = 0) (hχ : p.χ₀ < 0)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (huStar : 0 < uStar) (hd : 0 < d)
    (hmass : intervalDomainM.integral (u t) = uStar)
    (hmax : ∀ y, u t y ≤ u t x)
    (hMgap : uStar + d ≤ intervalDomainLift (u t) x.1)
    (hMB : intervalDomainLift (u t) x.1 ≤ B) :
    intervalDomain.timeDeriv u t x ≤
      -intervalDomainMMinimalMaxDissipationConstant p uStar d B := by sorry

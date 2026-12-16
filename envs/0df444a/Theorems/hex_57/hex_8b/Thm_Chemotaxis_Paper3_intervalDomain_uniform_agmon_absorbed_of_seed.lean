-- Prove2me | Theorems.hex_57.hex_8b.Thm_Chemotaxis_Paper3_intervalDomain_uniform_agmon_absorbed_of_seed
-- name    : Chemotaxis.Paper3.intervalDomain_uniform_agmon_absorbed_of_seed
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:58.729296+00:00
-- url     : https://prove2.me/theorems/578bb93c-796f-581b-863f-8f1323c54061
-- title:
--   Conditional uniform Agmon absorption from a seed moment
-- statement:
--   Let $(u,v)$ be a global classical parabolic–elliptic chemotaxis solution on $I=[0,1]$. Global means that the classical solution conditions hold on $(0,T)$ for every $T>0$. At each positive time the density $u$ is strictly positive and the signal $v$ is nonnegative on $I$. In the interior the equations are $u_t=u_{xx}-\chi_0\partial_x J+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$, with $J$ the model chemotactic flux and subscripts denoting derivatives. Both normal derivatives vanish at the endpoints. The model parameters are a positive integer $N$, exponents $\alpha,\gamma,m>0$ for logistic damping, signal production and the density dependence of chemotaxis, coefficients $\mu,\nu>0$ for signal removal and production, an unrestricted real chemotactic coefficient $\chi_0$, growth and damping coefficients $a,b\ge0$, and a signal sensitivity exponent $\beta\ge0$. The domain remains the unit interval, while $N$ is the integer entering the seed threshold.
--
--   The estimate is conditional on a uniform seed moment. Choose an increment $\rho>0$ and a seed exponent $q_0>\max\{1,\rho N/2\}$. Suppose the real constant $C_0$ satisfies $\int_0^1u(t,x)^{q_0}\,dx\le C_0$ for every $t>0$. For any exponent $q\ge q_0$ and any absorption coefficient $\varepsilon>0$, set $M=\max\{C_0,0\}$, $\theta=(q-q_0)/q$, $\kappa=(q+\rho-q_0)/q$, $\eta=(\theta+\kappa)/2$, $c=2M+2\sqrt{M(M/\varepsilon)}$, and $B=\max\{1,(4c+1)^{1/(1-\eta)}\}$. With $\partial_x$ denoting the spatial derivative,
--
--   $$
--   \int_0^1u(t,x)^{q+\rho}\,dx
--   \le \varepsilon\int_0^1\left|\partial_x\bigl(u(t,x)^{q/2}\bigr)\right|^2\,dx+M B^\kappa
--   \qquad\text{for every }t>0.
--   $$
--
--   The estimate bounds the higher moment by a gradient term with an arbitrarily prescribed positive coefficient and an explicit remainder independent of time.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMinimalUniformAgmon.lean, lines 35-235, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_47.hex_9f.Def_Chemotaxis_PDE_Interval_MoserAgmonInequality
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Mathlib

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomainExistence.MoserAgmonInequality
open Chemotaxis

theorem Chemotaxis.Paper3.intervalDomain_uniform_agmon_absorbed_of_seed
    {p : CM2Params} {rho p0 C0 pExp eps : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomain p u v)
    (hrho : 0 < rho)
    (hp0 : max 1 (rho * (p.N : ℝ) / 2) < p0)
    (hseed : ∀ t, 0 < t →
      intervalDomain.integral (fun x => (u t x) ^ p0) ≤ C0)
    (hpExp : p0 ≤ pExp) (heps : 0 < eps) :
    ∀ t, 0 < t →
      intervalDomain.integral (fun x => (u t x) ^ (pExp + rho)) ≤
        eps * intervalDomain.integral (fun x =>
          (intervalDomain.gradNorm
            (fun y => (u t y) ^ (pExp / 2)) x) ^ 2) +
        scalarSeedAgmonAbsorbConstant (max C0 0) pExp p0 rho eps := by sorry

-- Prove2me | Theorems.hex_a2.hex_d1.Thm_Chemotaxis_Paper3_exists_uniform_critical_bootstrap_damping
-- name    : Chemotaxis.Paper3.exists_uniform_critical_bootstrap_damping
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:15:01.433765+00:00
-- url     : https://prove2.me/theorems/a2d19918-93cc-54ef-997e-e8c070c5e42e
-- title:
--   Conditional uniform damping of higher integral energies
-- statement:
--   Let $p=(N,\alpha,\gamma,m,\mu,\nu,\chi_0,a,b,\beta)$ be a parameter set with $N$ a positive integer, $\alpha,\gamma,m,\mu,\nu$ positive real numbers, $a,b,\beta$ nonnegative real numbers and $\chi_0$ real. The exponents $\alpha,\gamma,m,\beta$ govern the reaction, signal production, density factor in the flux and signal sensitivity, respectively. The coefficients $\mu,\nu$ govern signal decay and production, $\chi_0$ multiplies chemotaxis, and $a,b$ govern the reaction. Assume $m=1$ and $\beta\ge1$. Fix real numbers $p_0,r,C_0$ with $p_0>\max\{1,\gamma N/2\}$ and $r\ge p_0$. Here $p_0$ is the exponent in the assumed integral bound, $r$ is the tested energy exponent, and $C_0$ is the prescribed bound.
--
--   There exists a real constant $D$ such that the following conditional estimate holds for every global classical density and signal pair $(u,v)$ on $[0,1]$. The pair is classical on every finite time horizon, with $u>0$ and $v\ge0$ on the closed interval at every positive time. For $t>0$ and $x\in(0,1)$ it satisfies $u_t=u_{xx}-\chi_0\partial_x[u(1+v)^{-\beta}v_x]+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. For every $t>0$, the spatial derivatives $u_x$ and $v_x$ vanish at both endpoints. If $\int_0^1u(t,x)^{p_0}\,dx\le C_0$ for every $t>0$, then for every $t>0$,
--   $$
--   \frac{1}{r}\frac{d}{dt}E_r(t)+E_r(t)\le D,\qquad E_r(t)=\int_0^1|u(t,x)|^r\,dx.
--   $$
--   Here $x$ is the spatial coordinate, $t$ is time, and $E_r$ is the integral energy of order $r$.
--
--   The result converts a uniform integral bound at the lower exponent into a differential damping inequality at the tested exponent. The constant is chosen before the solution pair and is uniform over all pairs meeting the prescribed bound.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMinimalUniformBootstrap.lean, lines 25-246, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_ef.hex_8a.Def_Chemotaxis_Paper2_IntervalDomainEnergyStep
import Mathlib

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis

theorem Chemotaxis.Paper3.exists_uniform_critical_bootstrap_damping
    (p : CM2Params) {p0 pExp C0 : ℝ}
    (hm : p.m = 1) (hbeta : 1 ≤ p.β)
    (hp0 : max 1 (p.γ * (p.N : ℝ) / 2) < p0)
    (hpExp : p0 ≤ pExp) :
    ∃ D : ℝ,
      ∀ (u v : ℝ → intervalDomain.Point → ℝ),
        IsPaper2GlobalClassicalSolution intervalDomainM p u v →
        (∀ t, 0 < t →
          intervalDomainM.integral (fun x => (u t x) ^ p0) ≤ C0) →
        ∀ t, 0 < t →
          (1 / pExp) * deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
            intervalDomainLpEnergy pExp u t ≤ D := by sorry

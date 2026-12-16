-- Prove2me | Theorems.hex_65.hex_50.Thm_Chemotaxis_SlowChemotaxis_exists_datum_finite_time_vanishing
-- name    : Chemotaxis.SlowChemotaxis.exists_datum_finite_time_vanishing
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:10:54.398413+00:00
-- url     : https://prove2.me/theorems/6550b53a-3cae-5973-b480-af049c9e6a3d
-- title:
--   Conditional finite-time loss of a positive lower bound for sublinear chemotactic flux
-- statement:
--   Consider the parabolic–elliptic chemotaxis system on the closed unit interval $[0,1]$. The parameter data contain a positive integer $N$, which does not enter the interval equations, and real parameters $m,\alpha,\gamma>0$, $\mu,\nu>0$, $a,b,\beta\ge0$, and $\chi_0$. The result is conditional on $\chi_0>0$ and $m<1$. Here $\chi_0$ is the chemotactic strength, $m$ is the population exponent in the flux, $\beta$ is the chemical sensitivity exponent, $a$ and $b$ are the population growth and damping coefficients, $\alpha$ is the damping exponent, $\mu$ and $\nu$ are the chemical removal and production coefficients, and $\gamma$ is the production exponent.
--
--   1. There exists a bounded continuous initial population density $u_0$ on $[0,1]$ with a uniform positive floor, meaning that some real $\eta>0$ satisfies $u_0(x)\ge\eta$ for every $x\in[0,1]$. At least one maximal continuation branch exists for this same datum.
--
--   2. Every maximal continuation branch for $u_0$ has a finite horizon $T_{\max}>0$ and classical population and chemical profiles $u$ and $v$. For time $t\in(0,T_{\max})$ and position $x\in(0,1)$ they satisfy $u_t=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$, where subscripts denote partial derivatives. At these times both outward normal derivatives vanish at $0$ and $1$, and $u>0$ and $v\ge0$ on $[0,1]$. The population profile converges uniformly on $[0,1]$ to $u_0$ as $t$ decreases to zero. The finite-horizon alternative is that either for every real $M$ there are $t\in(0,T_{\max})$ and $x\in(0,1)$ with $u(t,x)>M$, or for every real $\delta>0$ there are $t\in(0,T_{\max})$ and $x\in(0,1)$ with $u(t,x)<\delta$. The finite branch also satisfies the implication that if $m\ge1$, the first alternative holds. Its premise does not occur under $m<1$.
--
--   3. For each such branch the strict upper bound holds throughout the positive-time interval, and the population takes arbitrarily small values at times arbitrarily close to its finite horizon. Here $\delta$ is a positive threshold and $S$ is an arbitrary time strictly between zero and the horizon. Precisely,
--
--   $$
--   \begin{gathered}
--   \forall t\in(0,T_{\max})\ \forall x\in[0,1]\quad u(t,x)<3,\\
--   \forall\delta>0\ \forall S\in(0,T_{\max})\ \exists t\in(S,T_{\max})\ \exists x\in[0,1]\quad u(t,x)<\delta.
--   \end{gathered}
--   $$
--
--   The result identifies a single uniformly positive datum for which no maximal branch is global and upper blow-up is excluded on every branch. The terminal behavior asserted is loss of a uniform positive lower bound arbitrarily near the finite horizon, not attainment of zero during the classical lifespan.
-- source:
--   Chemotaxis/SlowChemotaxis/FiniteTimeVanishing.lean, lines 388-429, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology Set
open Chemotaxis

theorem Chemotaxis.SlowChemotaxis.exists_datum_finite_time_vanishing (p : CM2Params) (hχ : 0 < p.χ₀)
    (hm : p.m < 1) :
    ∃ u₀ : intervalDomainPoint → ℝ, PaperPositiveInitialDatum intervalDomainM u₀ ∧
      Nonempty (Paper2MaximalContinuation intervalDomainM p u₀) ∧
      ∀ branch : Paper2MaximalContinuation intervalDomainM p u₀,
        ∃ (Tmax : ℝ) (u v : ℝ → intervalDomainPoint → ℝ) (hT : 0 < Tmax)
          (hsol : IsPaper2ClassicalSolution intervalDomainM p Tmax u v)
          (htrace : InitialTrace intervalDomainM u₀ u)
          (halt : FiniteHorizonAlternative intervalDomainM Tmax u)
          (hmge : 1 ≤ p.m → MGeOneFiniteHorizonAlternative intervalDomainM Tmax u),
          branch = .finite Tmax u v hT hsol htrace halt hmge ∧
          (∀ t ∈ Ioo 0 Tmax, ∀ x, u t x < 3) ∧
          ∀ δ > 0, ∀ S ∈ Ioo 0 Tmax, ∃ t ∈ Ioo S Tmax, ∃ x, u t x < δ := by sorry

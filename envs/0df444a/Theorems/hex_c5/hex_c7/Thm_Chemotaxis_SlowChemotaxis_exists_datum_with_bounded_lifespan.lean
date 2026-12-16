-- Prove2me | Theorems.hex_c5.hex_c7.Thm_Chemotaxis_SlowChemotaxis_exists_datum_with_bounded_lifespan
-- name    : Chemotaxis.SlowChemotaxis.exists_datum_with_bounded_lifespan
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:10:53.708466+00:00
-- url     : https://prove2.me/theorems/c5c782a6-3ab8-5e0b-857d-612d756cc88a
-- title:
--   Conditional common lifespan bound for positive classical solutions
-- statement:
--   This conditional result assumes $\chi_0>0$ and $0<m<1$, where $\chi_0$ is the chemotactic sensitivity and $m$ is the density exponent in the flux. The population density $u$ and chemical concentration $v$ are classical on a time interval $(0,T)$ with $T>0$ and spatial domain $[0,1]$. They satisfy $u_t=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$ in $(0,1)$. Here $t$ denotes time, $x$ denotes position, and subscripts denote partial derivatives. The endpoint conditions are $u_x=v_x=0$ at both endpoints. The sign conditions are $u>0$ and $v\ge0$ throughout the closed interval at each solution time. The growth and damping coefficients satisfy $a,b\ge0$, the damping and signal-production exponents satisfy $\alpha,\gamma>0$, the chemical decay and production coefficients satisfy $\mu,\nu>0$, and the sensitivity attenuation exponent satisfies $\beta\ge0$. The parameter $N$ is a positive integer, with no further restriction on that parameter in the statement. The spatial equations are one-dimensional.
--
--   There exist a bounded continuous initial density $u_0$ with a uniformly positive lower bound on $[0,1]$ and a real number $\tau$ such that for every $T$ and every such classical pair $(u,v)$ whose density converges uniformly to $u_0$ as $t\downarrow0$, the following two conclusions hold.
--   $$
--   \begin{aligned}
--   &\text{(1)}\quad T\le\tau,\\
--   &\text{(2)}\quad u(t,x)<3\quad\text{for every }t\in(0,T)\text{ and every }x\in[0,1].
--   \end{aligned}
--   $$
--
--   The result gives a common upper bound on the horizons of all qualifying solutions with the selected initial trace, not only on maximal horizons. It also gives the same strict pointwise density bound on each of those intervals.
-- source:
--   Chemotaxis/SlowChemotaxis/FiniteTimeVanishing.lean, lines 309-386, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology Set
open Chemotaxis

theorem Chemotaxis.SlowChemotaxis.exists_datum_with_bounded_lifespan (p : CM2Params) (hχ : 0 < p.χ₀)
    (hm : p.m < 1) :
    ∃ u₀ : intervalDomainPoint → ℝ, PaperPositiveInitialDatum intervalDomainM u₀ ∧
      ∃ τ : ℝ, ∀ (T : ℝ) (u v : ℝ → intervalDomainPoint → ℝ),
        IsPaper2ClassicalSolution intervalDomainM p T u v →
        InitialTrace intervalDomainM u₀ u →
        T ≤ τ ∧ ∀ t ∈ Ioo 0 T, ∀ x, u t x < 3 := by sorry

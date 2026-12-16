-- Prove2me | Theorems.hex_82.hex_de.Thm_Chemotaxis_Paper3_intervalDomain_minimal2_signal_energy_exponential_decay
-- name    : Chemotaxis.Paper3.intervalDomain_minimal2_signal_energy_exponential_decay
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:31:13.299347+00:00
-- url     : https://prove2.me/theorems/82decbc8-0051-5415-8f9d-157d9c5d85ac
-- title:
--   Conditional exponential decay of the signal energy in the reaction-free linear-flux model
-- statement:
--   Let $u(t,x)$ be the cell density and $v(t,x)$ the chemical concentration of a global classical solution on $[0,1]$ for positive times $t$. The density is uniformly bounded in space and positive time and is pointwise positive on $(0,1)$ at every positive time. In the interior the equations are $u_t=u_{xx}-\chi_0\partial_x\bigl(u(1+v)^{-\beta}v_x\bigr)$ and $0=v_{xx}-\mu v+\nu u$, with $u_x=v_x=0$ at both endpoints. Subscripts denote partial derivatives. The density exponent in the chemotactic flux and the production exponent are both one, and both logistic coefficients vanish. Here $\mu>0$ is the chemical degradation rate, $\nu>0$ is the production coefficient, $\beta\ge 1$ is the sensitivity exponent, and $\chi_0>0$ is the chemotactic strength. Let $u_*>0$ and $v_*\ge 0$ be constant equilibrium densities with $\mu v_*=\nu u_*$ and with vanishing logistic reaction, which is automatic in this model. Require $\int_0^1 u(t,x)\,dx=u_*$ for every $t>0$. Let $\bar u>0$ and $\underline v\ge 0$ be such that, for all sufficiently large $t$, $\|u(t,\cdot)\|_\infty\le\bar u$ and $v(t,x)\ge\underline v$ for every $x\in[0,1]$. The norm denotes the supremum of the absolute value on $[0,1]$. The decay is conditional on these mass and eventual bounds and on the strict threshold $\chi_0<\min\{C_\beta/2,\sqrt{C_\beta},\mu(1+\underline v)^\beta/(\nu\bar u)\}$, where $C_\beta$ is the prescribed sensitivity threshold coefficient whose formula is not supplied. Define $E(t)=\int_0^1\bigl(\mu|v(t,x)-v_*|^2+|\partial_x(v(t,x)-v_*)|^2\bigr)\,dx$. There exist a starting time $s>0$ and a decay rate $\lambda>0$ such that for every $t\ge s$,
--   $$
--   E(t)\le E(s)\exp\bigl(-\lambda(t-s)\bigr).
--   $$
--
--   The estimate quantifies exponential decay of the spatially integrated squared signal deviation and squared signal gradient from a positive starting time onward.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMinimalSignalEnergy.lean, lines 1647-1789, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_ed.hex_93.Def_Chemotaxis_Paper3_EventualGlobalStability
import Definitions.hex_f8.hex_76.Def_Chemotaxis_Paper3_LyapunovFunction
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open Filter MeasureTheory Set Topology
open scoped Interval Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1

theorem Chemotaxis.Paper3.intervalDomain_minimal2_signal_energy_exponential_decay
    (p : CM2Params) (hm : p.m = 1)
    (ha0 : p.a = 0) (hb0 : p.b = 0) (hgamma : p.γ = 1)
    (hbeta : 1 ≤ p.β) {uStar vStar uBar vLower : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (huBar : 0 < uBar) (hvLower : 0 ≤ vLower)
    (hchi : 0 < p.χ₀)
    (hthreshold : p.χ₀ < chiMinimal2Formula p uBar vLower)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomain u uStar)
    (hupper : ∀ᶠ t : ℝ in atTop,
      intervalDomain.supNorm (u t) ≤ uBar)
    (hfloor : ∀ᶠ t : ℝ in atTop,
      ∀ x : intervalDomainPoint, vLower ≤ v t x) :
    ∃ s > 0, ∃ rate > 0, ∀ t, s ≤ t →
      chemotaxisSignalEnergy intervalDomain p.μ vStar v t ≤
        chemotaxisSignalEnergy intervalDomain p.μ vStar v s *
          Real.exp (-rate * (t - s)) := by sorry

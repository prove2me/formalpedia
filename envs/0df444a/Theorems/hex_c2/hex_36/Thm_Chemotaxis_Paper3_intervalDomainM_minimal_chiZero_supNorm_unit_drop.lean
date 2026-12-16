-- Prove2me | Theorems.hex_c2.hex_36.Thm_Chemotaxis_Paper3_intervalDomainM_minimal_chiZero_supNorm_unit_drop
-- name    : Chemotaxis.Paper3.intervalDomainM_minimal_chiZero_supNorm_unit_drop
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:31:09.54608+00:00
-- url     : https://prove2.me/theorems/c2364ec7-76ee-579c-a37d-cb2174fdb020
-- title:
--   Conditional one unit sup norm decrease in the absence of chemotaxis
-- statement:
--   Let $u$ be the population density and $v$ the chemical concentration of a global classical solution on $[0,1]$, classical on every finite positive time interval. At every positive time, $u>0$ and $v\ge 0$ on the closed interval, and the spatial derivatives of both functions vanish at $0$ and $1$. Assume that $u$ is uniformly bounded in space and time. The population reaction coefficients $a$ and $b$ and the chemotactic coefficient $\chi_0$ are all zero. Thus the interior equations are $u_t=u_{xx}$ and $0=v_{xx}-\mu v+\nu u^\gamma$, where $t$ is time, $x$ is position, $\mu>0$ and $\nu>0$ are the signal decay and production coefficients, and $\gamma>0$ is the signal production exponent. The model also allows a positive integer dimension parameter $N$, a positive reaction exponent $\alpha$, a positive population flux exponent $m$, and a nonnegative signal sensitivity exponent $\beta$. These parameters do not enter the reduced equations, and the spatial domain remains $[0,1]$.
--
--   Fix a reference density $u_*>0$ and assume $\int_0^1 u(t,x)\,dx=u_*$ for every $t>0$. For any starting time $s>0$ and excess threshold $d>0$ satisfying $u_*+d\le\|u(s,\cdot)\|_\infty$, the conditional estimate is
--   $$
--   \|u(s+1,\cdot)\|_\infty\le\|u(s,\cdot)\|_\infty-\frac{e^{-1/4}}{\sqrt{8\pi}}\,d.
--   $$
--   The norm $\|\cdot\|_\infty$ is the supremum of the absolute value on $[0,1]$. The coefficient multiplying $d$ is a fixed positive lower bound for the direct Gaussian contribution to the Neumann heat kernel on the unit time window.
--
--   This estimate quantifies the decrease in the population sup norm over one unit of time when its starting value exceeds the conserved spatial mean by at least $d$.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMMinimalChiNonposConvergence.lean, lines 751-877, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_ed.hex_93.Def_Chemotaxis_Paper3_EventualGlobalStability
import Definitions.hex_40.hex_53.Def_Chemotaxis_Paper3_IntervalDomainUniformHeatKernelFloor
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.PDE
open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1

theorem Chemotaxis.Paper3.intervalDomainM_minimal_chiZero_supNorm_unit_drop
    (p : CM2Params) (ha : p.a = 0) (hb : p.b = 0) (hχ : p.χ₀ = 0)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    {a uStar d : ℝ} (ha0 : 0 < a)
    (huStar : 0 < uStar) (hd : 0 < d)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomainM u uStar)
    (hgap : uStar + d ≤ intervalDomainM.supNorm (u a)) :
    intervalDomainM.supNorm (u (a + 1)) ≤
      intervalDomainM.supNorm (u a) - unitWindowHeatKernelFloor * d := by sorry

-- Prove2me | Theorems.hex_81.hex_31.Thm_Chemotaxis_Paper2_BFormPositiveDatumNegPart_NeumannLinearDriftComparisonForRegularSolutions_neumann_interval_comparison_with_drift
-- name    : Chemotaxis.Paper2.BFormPositiveDatumNegPart.NeumannLinearDriftComparisonForRegularSolutions.neumann_interval_comparison_with_drift
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:16:00.250582+00:00
-- url     : https://prove2.me/theorems/81312650-dcf5-5037-9d2c-65c7ee45b810
-- title:
--   Conditional Neumann comparison for a linear drift and reaction equation on the unit interval
-- statement:
--   Let $T\in\mathbb R$ be the terminal time, let $B,C\colon\mathbb R\times\mathbb R\to\mathbb R$ be the drift and reaction coefficients, respectively, let $u_0\colon\mathbb R\to\mathbb R$ be the initial profile, and let $u\colon\mathbb R\times\mathbb R\to\mathbb R$ be the candidate supersolution. The comparison is conditional. For every candidate subsolution $w\colon\mathbb R\times\mathbb R\to\mathbb R$, assume $T>0$ and that $B$ and $C$ are uniformly bounded in absolute value on the closed strip $[0,T]\times[0,1]$. Assume also that there is a constant $L\ge 0$ such that $|C(t,x)a-C(t,x)b|\le L|a-b|$ for every $t\in[0,T]$, $x\in[0,1]$, and $a,b\in\mathbb R$. Here $t$ denotes time, $x$ denotes position, and $a$ and $b$ are arbitrary values of the scalar state.
--
--   Assume that $u$ is a classical supersolution and that $w$ is a classical subsolution with the same coefficients and homogeneous Neumann data. Both functions are continuous and uniformly bounded in absolute value on the closed strip. Their first time and space derivatives exist for $0<t<T$ and $x\in[0,1]$, and their second space derivatives exist for $0<t<T$ and $x\in(0,1)$. For a function $v$ equal to $u$ or $w$, write $v_t$, $v_x$, and $v_{xx}$ for these derivatives, respectively. The differential expression $v_t-Bv_x-Cv-v_{xx}$ is nonnegative for $v=u$ and nonpositive for $v=w$ at every point of $(0,T)\times(0,1)$. The boundary condition is $v_x(t,0)=v_x(t,1)=0$ for every $0<t<T$. Finally, assume $u(0,x)=u_0(x)$ and $w(0,x)\le u_0(x)$ for every $x\in[0,1]$. Then
--
--   $$
--   w(t,x)\le u(t,x)\qquad\text{for every }0<t<T\text{ and every }x\in[0,1].
--   $$
--
--   The result propagates the initial ordering between a classical subsolution and a classical supersolution to all strictly intermediate times, including both spatial endpoints, even though the differential inequalities are imposed only in the spatial interior.
-- source:
--   Chemotaxis/Paper2/IntervalBFormLinearDriftComparisonForRegularSolutions.lean, lines 757-1033, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ad.hex_80.Def_Chemotaxis_Paper2_IntervalBFormLinearDriftComparisonRegular
import Mathlib

set_option maxSynthPendingDepth 3

open Set Filter Topology
open scoped Topology
open Chemotaxis.IntervalDomain (intervalDomain intervalDomainLift intervalDomainPoint)
open Chemotaxis.Paper2
open Chemotaxis
open Chemotaxis.Paper2.BFormPositiveDatumNegPart
open Chemotaxis.PDE.ParabolicMaxPrinciple

theorem Chemotaxis.Paper2.BFormPositiveDatumNegPart.NeumannLinearDriftComparisonForRegularSolutions.neumann_interval_comparison_with_drift
    {T : ℝ} {B C : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} :
    NeumannLinearDriftComparisonRegular T B C u₀ u := by sorry

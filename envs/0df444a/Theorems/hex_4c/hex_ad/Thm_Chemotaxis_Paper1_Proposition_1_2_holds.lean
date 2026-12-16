-- Prove2me | Theorems.hex_4c.hex_ad.Thm_Chemotaxis_Paper1_Proposition_1_2_holds
-- name    : Chemotaxis.Paper1.Proposition_1_2.holds
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:45:08.335683+00:00
-- url     : https://prove2.me/theorems/4cadeb9a-b364-5440-9f63-6c105f266629
-- title:
--   Uniform convergence to the positive constant state in two chemotaxis regimes
-- statement:
--   Consider the parabolic–elliptic chemotaxis system on the spatial line $\mathbb R$, with time $t$ and spatial coordinate $x$. The real parameters $m$, $\alpha$, and $\gamma$ are respectively the exponents in the chemotactic flux, the logistic reaction factor, and the elliptic source. They satisfy $m\ge 1$, $\alpha\ge 1$, and $\gamma\ge 1$. The real parameter $\chi$ is the chemotactic coefficient. For every such parameter choice in either regime below and every bounded, uniformly continuous datum $u_0$ on $\mathbb R$ with $u_0(x)\ge 0$ for all $x$ and a common lower bound $u_0(x)\ge d$ for all $x$ for some $d>0$, the stated conclusion holds.
--
--   1. If $\chi\le 0$, there exists a global classical Cauchy solution whose density converges uniformly to $1$.
--   2. If $0<\chi<\tfrac12$ and $m+\gamma-1\le\alpha$, there exists a global classical Cauchy solution whose density converges uniformly to $1$.
--
--   In each case, the solution consists of a real-valued density $u(t,x)$ and a real-valued elliptic field $v(t,x)$. On every strip $0<t<S$ with $S>0$ and $x\in\mathbb R$, $u$ is differentiable in time, both fields are differentiable in space, and they satisfy pointwise the system
--   $$
--   \begin{aligned}
--   \partial_t u &= \partial_x^2 u-\chi\,\partial_x\!\left(u^m\partial_x v\right)+u\left(1-u^\alpha\right), \\
--   \partial_x^2 v-v+u^\gamma &= 0.
--   \end{aligned}
--   $$
--   Here $\partial_t$ denotes time differentiation and $\partial_x$ and $\partial_x^2$ denote first and second spatial differentiation. No spatial boundary condition or condition at spatial infinity is imposed. The density satisfies $u(t,x)>0$ for every $t>0$ and every $x\in\mathbb R$, and $u(0,x)=u_0(x)$ for every $x\in\mathbb R$. Its initial trace is uniform from the right, meaning that for every tolerance $\varepsilon>0$ there exists $\delta>0$ such that $|u(t,x)-u_0(x)|<\varepsilon$ for every $0\le t<\delta$ and every $x\in\mathbb R$. Uniform convergence to $1$ means that for every $\varepsilon>0$ there exists a real time threshold $T$ such that $|u(t,x)-1|<\varepsilon$ for every $t\ge T$ and every $x\in\mathbb R$.
--
--   The result gives an existence-based stabilization statement on the whole line. In each parameter regime, every admissible datum generates at least one global solution whose density approaches the positive constant state uniformly in space.
--
--   See also Shen (arXiv 2605.04401v1), Proposition 1.2, PDF p. 7.
-- source:
--   Chemotaxis/Paper1/Proposition12BothSigns.lean, lines 19-21, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_78.hex_f7.Def_Chemotaxis_Paper1_TravelingWaveEstimates
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper1

theorem Chemotaxis.Paper1.Proposition_1_2.holds : Proposition_1_2 := by sorry

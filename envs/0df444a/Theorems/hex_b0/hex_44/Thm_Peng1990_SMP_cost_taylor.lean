-- Prove2me | Theorems.hex_b0.hex_44.Thm_Peng1990_SMP_cost_taylor
-- name    : Peng1990.SMP.cost_taylor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:11:44.043918+00:00
-- url     : https://prove2.me/theorems/b0444a6c-896c-480f-8852-75a8f2a0357e
-- title:
--   Second-order Taylor expansion of the cost along a spike variation
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$, $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration, and $L^2_{\mathcal F}(0,T)$ denotes the progressively measurable processes $H$ with $E\int_0^T|H(s)|^2ds<\infty$. We use the mission's control problem: state equation $dx=g(x,v)\,dt+\sum_j\sigma^j(x,v)\,dB^j$, $x(0)=x_0$, controls $v$ progressive with values in $U$ and all moments bounded, cost $J(v)=E\big[\int_0^Tl(x,v)\,dt+h(x(T))\big]$, under Assumption 3 of the paper ($g,\sigma,l,h$ twice continuously differentiable in $x$ with bounded derivatives, growth bounds in $(x,v)$). Let $u$ be admissible with state $y$ and finite cost, $v_0\in U$, $D$ progressive, $\tau<T$, and suppose $x^\varepsilon,y_1^\varepsilon,y_2^\varepsilon$ are the perturbed states and the first and second variations for the spike perturbation $u^\varepsilon$, satisfying the estimates of Lemma 1 (bundled as `VarData`). If each $(x^\varepsilon,u^\varepsilon)$ has finite cost, then
--   $$J(u^\varepsilon)-J(u)-\Lambda^\varepsilon=o(\varepsilon)\quad(\varepsilon\downarrow0),$$
--   where $\Lambda^\varepsilon$ (`costLin`) is
--   $$E\int_0^T\Big(l(y,u^\varepsilon)-l(y,u)+l_x\cdot(y_1+y_2)+\tfrac12\,y_1^\top l_{xx}y_1\Big)dt+E\Big[h_x\cdot(y_1+y_2)(T)+\tfrac12\,y_1(T)^\top h_{xx}y_1(T)\Big].$$
--
--   This is one step of the proof of the stochastic maximum principle (Peng 1990).
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. Taylor expansion of the cost using the variational equations (5)-(6)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.cost_taylor {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {cp : Peng1990.SMP.ControlProblem n k d} {y : ℝ≥0 → Ω → Fin n → ℝ}
  {u : ℝ≥0 → Ω → Fin k → ℝ} {D : Set (ℝ≥0 × Ω)} {v0 : Fin k → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B)
  (h3 : Peng1990.SMP.Assumption3 cp) (hu : Peng1990.SMP.IsAdmissible cp (Peng1990.SMP.brownianFiltration hB) P u)
  (hy : Peng1990.SMP.SolvesState cp (Peng1990.SMP.brownianFiltration hB) P B u y)
  (hc : Peng1990.SMP.CostIntegrable cp P y u) (hv0 : v0 ∈ cp.U)
  (hD : Peng1990.SMP.ProgSet (Peng1990.SMP.brownianFiltration hB) D) (τ : ℝ≥0) (hτ : τ < cp.T)
  {xε y1 y2 : ℝ → ℝ≥0 → Ω → Fin n → ℝ}
  (hV : Peng1990.SMP.VarData cp (Peng1990.SMP.brownianFiltration hB) P B y u D τ v0 xε y1 y2)
  (hcε : ∀ ε > 0, Peng1990.SMP.CostIntegrable cp P (xε ε) (Peng1990.SMP.perturb u D τ ε v0)) :
    (fun ε => cost cp P (xε ε) (perturb u D τ ε v0) - cost cp P y u
        - costLin cp P y u (perturb u D τ ε v0) (y1 ε) (y2 ε)) =o[𝓝[>] 0] (fun ε => ε) := by sorry

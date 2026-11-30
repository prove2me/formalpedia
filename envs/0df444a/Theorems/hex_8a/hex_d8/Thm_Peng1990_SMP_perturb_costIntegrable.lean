-- Prove2me | Theorems.hex_8a.hex_d8.Thm_Peng1990_SMP_perturb_costIntegrable
-- name    : Peng1990.SMP.perturb_costIntegrable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:28.669674+00:00
-- url     : https://prove2.me/theorems/8ad87ba4-1662-5f93-b8d0-f2d736c035ef
-- title:
--   Spike variations of a control with finite cost have finite cost
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$ and $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration. Let $(g,\sigma,l,h)$ be the data of the control problem (1)-(2) satisfying Assumption (3), with control domain $U$ and horizon $T$, driven by $B$ with filtration $(\mathcal F^t)$. Let $u$ be admissible with trajectory $y$ and finite cost (both terms of (2) integrable), $v_0\in U$, $D$ progressive, and let $x$ be a trajectory of the spike variation $u^\varepsilon$ (`perturb u D τ ε v0`). Then $l(x,u^\varepsilon)$ is integrable on $[0,T]\times\Omega$ and $h(x(T))$ is integrable.
--
--   This is part of the stochastic-calculus layer needed for the maximum principle: the mission's definitions contain no Itô calculus, so isometry, density, moment and product-rule results are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. p. 968, eq. (2)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.perturb_costIntegrable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {cp : Peng1990.SMP.ControlProblem n k d} {y : ℝ≥0 → Ω → Fin n → ℝ}
  {u : ℝ≥0 → Ω → Fin k → ℝ} {D : Set (ℝ≥0 × Ω)} {v0 : Fin k → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B)
  (h3 : Peng1990.SMP.Assumption3 cp) (hu : Peng1990.SMP.IsAdmissible cp (Peng1990.SMP.brownianFiltration hB) P u)
  (hy : Peng1990.SMP.SolvesState cp (Peng1990.SMP.brownianFiltration hB) P B u y)
  (hc : Peng1990.SMP.CostIntegrable cp P y u) (hv0 : v0 ∈ cp.U)
  (hD : Peng1990.SMP.ProgSet (Peng1990.SMP.brownianFiltration hB) D) (τ : ℝ≥0) (ε : ℝ) {x : ℝ≥0 → Ω → Fin n → ℝ}
  (hx : Peng1990.SMP.SolvesState cp (Peng1990.SMP.brownianFiltration hB) P B (Peng1990.SMP.perturb u D τ ε v0) x) :
    CostIntegrable cp P x (perturb u D τ ε v0) := by sorry

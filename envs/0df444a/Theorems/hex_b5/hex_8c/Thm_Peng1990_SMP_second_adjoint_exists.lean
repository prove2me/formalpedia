-- Prove2me | Theorems.hex_b5.hex_8c.Thm_Peng1990_SMP_second_adjoint_exists
-- name    : Peng1990.SMP.second_adjoint_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:45.545041+00:00
-- url     : https://prove2.me/theorems/b58c6a26-a628-52be-90ad-40c8da54007a
-- title:
--   Existence of a symmetric second-order adjoint process (20)
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$ and $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration. Let $(g,\sigma,l,h)$ be the data of the control problem (1)-(2) satisfying Assumption (3), with control domain $U$ and horizon $T$, driven by $B$ with filtration $(\mathcal F^t)$. If $u$ is admissible with trajectory $y$ and $(p,K)$ solves (19), there exist $(P,Q)$, with $P(t)$ and every $Q_j(t)$ symmetric for all $t\le T$ and $\omega$, solving
--   $$-dP=\Big[g_x^*P+Pg_x+\sum_j\sigma_x^{j*}P\sigma_x^j+\sum_j(\sigma_x^{j*}Q_j+Q_j\sigma_x^j)+H_{xx}(y,u,p,K)\Big]dt-\sum_jQ_j\,dB^j,\quad P(T)=h_{xx}(y(T)).$$
--
--   This is part of the stochastic-calculus layer needed for the maximum principle: the mission's definitions contain no Itô calculus, so isometry, density, moment and product-rule results are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. p. 975, eq. (20)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.second_adjoint_exists {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {cp : Peng1990.SMP.ControlProblem n k d} {y : ℝ≥0 → Ω → Fin n → ℝ}
  {u : ℝ≥0 → Ω → Fin k → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B) (h3 : Peng1990.SMP.Assumption3 cp)
  (hu : Peng1990.SMP.IsAdmissible cp (Peng1990.SMP.brownianFiltration hB) P u)
  (hy : Peng1990.SMP.SolvesState cp (Peng1990.SMP.brownianFiltration hB) P B u y) {p : ℝ≥0 → Ω → Fin n → ℝ}
  {K : Fin d → ℝ≥0 → Ω → Fin n → ℝ}
  (h1 : Peng1990.SMP.SolvesFirstAdjoint cp (Peng1990.SMP.brownianFiltration hB) P B y u p K) :
    ∃ (Pm : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ) (Q : Fin d → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ),
      (∀ t ≤ cp.T, ∀ ω, (Pm t ω).IsSymm) ∧ (∀ j, ∀ t ≤ cp.T, ∀ ω, (Q j t ω).IsSymm) ∧
      SolvesSecondAdjoint cp (brownianFiltration hB) P B y u p K Pm Q := by sorry

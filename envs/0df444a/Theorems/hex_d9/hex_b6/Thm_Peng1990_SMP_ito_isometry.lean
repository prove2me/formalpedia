-- Prove2me | Theorems.hex_d9.hex_b6.Thm_Peng1990_SMP_ito_isometry
-- name    : Peng1990.SMP.ito_isometry
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:11:17.011055+00:00
-- url     : https://prove2.me/theorems/d9b6ae6e-22d8-59e7-ae8b-c8498f4740c9
-- title:
--   Itô isometry
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$, $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration, and $L^2_{\mathcal F}(0,T)$ denotes the progressively measurable processes $H$ with $E\int_0^T|H(s)|^2ds<\infty$. Following the mission's definition, $J$ is an Itô integral of $H$ against the process $W$ on $[0,T]$ if $H\in L^2_{\mathcal F}(0,T)$, $J$ is adapted, and there are simple integrands $H_m$ with $E\int_0^T|H_m-H|^2\to0$ and $E|\int_0^tH_m\,dW-J(t)|^2\to0$ for all $t\le T$. If $J,J'$ are Itô integrals of $H,H'$ against $B^j,B^{j'}$ respectively, then for every $t\le T$
--   $$E[J(t)J'(t)]=\mathbf 1_{j=j'}\,E\int_0^tH(s)H'(s)\,ds .$$
--
--   This is part of the stochastic-calculus layer needed for the maximum principle; the mission's definitions contain no Itô calculus, so these facts are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. Itô isometry (Ikeda-Watanabe, Ch. II, Sec. 1)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.ito_isometry {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {H H' J J' : ℝ≥0 → Ω → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B) {j j' : Fin d}
  (hJ : Peng1990.SMP.IsItoIntegral (Peng1990.SMP.brownianFiltration hB) P T (fun (s : ℝ≥0) (ω : Ω) => B s ω j) H J)
  (hJ' : Peng1990.SMP.IsItoIntegral (Peng1990.SMP.brownianFiltration hB) P T (fun (s : ℝ≥0) (ω : Ω) => B s ω j') H' J')
  {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, J t ω * J' t ω ∂P =
      if j = j' then
        ∫ ω, ∫ s in Set.Icc (0 : ℝ) t, H s.toNNReal ω * H' s.toNNReal ω ∂volume ∂P
      else 0 := by sorry

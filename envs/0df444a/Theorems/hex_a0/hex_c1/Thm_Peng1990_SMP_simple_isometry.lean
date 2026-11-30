-- Prove2me | Theorems.hex_a0.hex_c1.Thm_Peng1990_SMP_simple_isometry
-- name    : Peng1990.SMP.simple_isometry
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:22.674654+00:00
-- url     : https://prove2.me/theorems/a0c14eb6-f504-4778-8953-2a21ad64ed16
-- title:
--   Itô isometry for simple integrands
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$ and $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration. A simple integrand on $[0,T]$ is $H(s)=\sum_i\xi_i\mathbf 1_{(t_i,t_{i+1}]}(s)$ for a partition $0=t_0\le\dots\le t_r=T$ with $\xi_i\in L^2$ and $\mathcal F^{t_i}$-measurable; its elementary integral is $I_t(H)=\int_0^tH\,dB^j=\sum_i\xi_i\,(B^j(t_{i+1}\wedge t)-B^j(t_i\wedge t))$. For simple integrands $H,H'$ on $[0,T]$, coordinates $j,j'$ and $t\le T$,
--   $$E\Big[\int_0^tH\,dB^j\int_0^tH'\,dB^{j'}\Big]=\mathbf 1_{j=j'}\,E\int_0^tH(s)H'(s)\,ds .$$
--
--   This is part of the stochastic-calculus layer needed for the maximum principle: the mission's definitions contain no Itô calculus, so isometry, density, moment and product-rule results are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. Itô isometry (Ikeda-Watanabe, Ch. II, Sec. 1)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.simple_isometry {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B) {T : ℝ≥0}
  (H H' : Peng1990.SMP.SimpleIntegrand (Peng1990.SMP.brownianFiltration hB) P T) (j j' : Fin d) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, H.integral (fun s ω => B s ω j) t ω * H'.integral (fun s ω => B s ω j') t ω ∂P =
      if j = j' then
        ∫ ω, ∫ s in Set.Icc (0 : ℝ) t, H.eval s.toNNReal ω * H'.eval s.toNNReal ω ∂volume ∂P
      else 0 := by sorry

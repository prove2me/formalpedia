-- Prove2me | Theorems.hex_4d.hex_be.Thm_Peng1990_SMP_ito_condExp_cov
-- name    : Peng1990.SMP.ito_condExp_cov
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:11:20.227053+00:00
-- url     : https://prove2.me/theorems/4dbe9821-eccf-5b9d-a71f-71796b9cbc38
-- title:
--   Conditional Itô isometry
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$, $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration, and $L^2_{\mathcal F}(0,T)$ denotes the progressively measurable processes $H$ with $E\int_0^T|H(s)|^2ds<\infty$. Following the mission's definition, $J$ is an Itô integral of $H$ against the process $W$ on $[0,T]$ if $H\in L^2_{\mathcal F}(0,T)$, $J$ is adapted, and there are simple integrands $H_m$ with $E\int_0^T|H_m-H|^2\to0$ and $E|\int_0^tH_m\,dW-J(t)|^2\to0$ for all $t\le T$. If $J,J'$ are Itô integrals of $H,H'$ against $B^j,B^{j'}$ and $s\le t\le T$, then almost surely
--   $$E\big[(J(t)-J(s))(J'(t)-J'(s))\,\big|\,\mathcal F^s\big]=E\Big[\mathbf 1_{j=j'}\int_s^tH(r)H'(r)\,dr\ \Big|\ \mathcal F^s\Big].$$
--
--   This is part of the stochastic-calculus layer needed for the maximum principle; the mission's definitions contain no Itô calculus, so these facts are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. conditional Itô isometry

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.ito_condExp_cov {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {H H' J J' : ℝ≥0 → Ω → ℝ}
  (hB : Peng1990.SMP.IsStdBrownian P B) {j j' : Fin d}
  (hJ : Peng1990.SMP.IsItoIntegral (Peng1990.SMP.brownianFiltration hB) P T (fun (s : ℝ≥0) (ω : Ω) => B s ω j) H J)
  (hJ' : Peng1990.SMP.IsItoIntegral (Peng1990.SMP.brownianFiltration hB) P T (fun (s : ℝ≥0) (ω : Ω) => B s ω j') H' J')
  {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) :
    P[fun ω => (J t ω - J s ω) * (J' t ω - J' s ω) | brownianFiltration hB s] =ᵐ[P]
      P[fun ω => if j = j' then
          ∫ r in Set.Ioc (s : ℝ) t, H r.toNNReal ω * H' r.toNNReal ω else 0
        | brownianFiltration hB s] := by sorry

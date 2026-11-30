-- Prove2me | Theorems.hex_78.hex_42.Thm_Peng1990_SMP_ito_zero
-- name    : Peng1990.SMP.ito_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:11:11.841548+00:00
-- url     : https://prove2.me/theorems/78426aa1-b044-552c-8ed7-9841097451ce
-- title:
--   The Itô integral of zero
-- statement:
--   Let $(\mathcal F^t)$ be a filtration and $W$ a process. Following the mission's definition, $J$ is an Itô integral of $H$ against the process $W$ on $[0,T]$ if $H\in L^2_{\mathcal F}(0,T)$, $J$ is adapted, and there are simple integrands $H_m$ with $E\int_0^T|H_m-H|^2\to0$ and $E|\int_0^tH_m\,dW-J(t)|^2\to0$ for all $t\le T$. The zero process is an Itô integral of the zero integrand against $W$.
--
--   This is part of the stochastic-calculus layer needed for the maximum principle; the mission's definitions contain no Itô calculus, so these facts are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. construction of the Itô integral

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.ito_zero {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
  {W : ℝ≥0 → Ω → ℝ} :
    IsItoIntegral 𝓕 P T W (fun _ _ => 0) (fun _ _ => 0) := by sorry

-- Prove2me | Theorems.hex_85.hex_30.Thm_Peng1990_SMP_ito_congr
-- name    : Peng1990.SMP.ito_congr
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:11:12.255155+00:00
-- url     : https://prove2.me/theorems/8530e8d3-0643-5a5d-88eb-f26aa4a89a66
-- title:
--   Itô integrals are determined up to modification
-- statement:
--   Let $(\mathcal F^t)$ be a filtration and $W$ a process. Following the mission's definition, $J$ is an Itô integral of $H$ against the process $W$ on $[0,T]$ if $H\in L^2_{\mathcal F}(0,T)$, $J$ is adapted, and there are simple integrands $H_m$ with $E\int_0^T|H_m-H|^2\to0$ and $E|\int_0^tH_m\,dW-J(t)|^2\to0$ for all $t\le T$. If $J$ is an Itô integral of $H$ against $W$, and $J'$ is an adapted process with $J'(t)=J(t)$ a.s. for every $t\le T$, then $J'$ is also an Itô integral of $H$.
--
--   This is part of the stochastic-calculus layer needed for the maximum principle; the mission's definitions contain no Itô calculus, so these facts are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. construction of the Itô integral

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.ito_congr {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
  {W H J J' : ℝ≥0 → Ω → ℝ} (hJ : Peng1990.SMP.IsItoIntegral 𝓕 P T W H J) (hJ'a : StronglyAdapted 𝓕 J')
  (h : ∀ t ≤ T, J t =ᵐ[P] J' t) :
    IsItoIntegral 𝓕 P T W H J' := by sorry

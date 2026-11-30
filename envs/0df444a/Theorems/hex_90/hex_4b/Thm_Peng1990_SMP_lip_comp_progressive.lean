-- Prove2me | Theorems.hex_90.hex_4b.Thm_Peng1990_SMP_lip_comp_progressive
-- name    : Peng1990.SMP.lip_comp_progressive
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:12:20.991742+00:00
-- url     : https://prove2.me/theorems/904bc70c-4317-49c7-97e1-3d09aedaf826
-- title:
--   Composition of a progressive process with a Lipschitz random field
-- statement:
--   Let $(\mathcal F^t)$ be a filtration and $b:[0,\infty)\times\Omega\times\mathbb R^\iota\to\mathbb R^\iota$ be such that $(s,\omega)\mapsto b(s,\omega,x)$ is progressive for each fixed $x$ and $|b(s,\omega,x)-b(s,\omega,x')|\le L|x-x'|$. If $x(s,\omega)$ is progressive, then so is $(s,\omega)\mapsto b(s,\omega,x(s,\omega))$.
--
--   This is the SDE layer used for the state equation, the variational equations and their moment estimates (Lemma 1 of the paper).
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. SDE theory (Ikeda-Watanabe, Ch. IV)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.lip_comp_progressive {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι : Type*} [Fintype ι]
  {𝓕 : Filtration ℝ≥0 mΩ} {b : ℝ≥0 → Ω → (ι → ℝ) → ι → ℝ} {L : ℝ}
  (hb : ∀ (x : ι → ℝ), IsStronglyProgressive 𝓕 fun (s : ℝ≥0) (ω : Ω) => b s ω x)
  (hl : ∀ (s : ℝ≥0) (ω : Ω) (x x' : ι → ℝ), ‖b s ω x - b s ω x'‖ ≤ L * ‖x - x'‖) {x : ℝ≥0 → Ω → ι → ℝ}
  (hx : IsStronglyProgressive 𝓕 x) :
    IsStronglyProgressive 𝓕 (fun s ω => b s ω (x s ω)) := by sorry

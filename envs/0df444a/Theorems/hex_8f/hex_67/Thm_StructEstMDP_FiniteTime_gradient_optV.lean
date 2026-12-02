-- Prove2me | Theorems.hex_8f.hex_67.Thm_StructEstMDP_FiniteTime_gradient_optV
-- name    : StructEstMDP.FiniteTime.gradient_optV
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:41:22.992697+00:00
-- url     : https://prove2.me/theorems/8f67dc59-dfd5-542a-8097-3f42bd8f49f0
-- title:
--   Gradient of the soft-optimal value: $\nabla_\theta\mathbb E_\rho V_\theta=\mathbb E_{\pi_\theta}[\sum_t\gamma^t\nabla_\theta r]$
-- statement:
--   Let $\mathcal S,\mathcal A$ be finite nonempty sets, $P$ a transition kernel, $\rho$ an initial distribution on $\mathcal S$, and $0\le\gamma<1$. Let the reward $r(s,a;\theta)$, $\theta\in\mathbb R^p$, satisfy Assumption 3: each $r(s,a;\cdot)$ is differentiable, $\|\nabla_\theta r(s,a;\theta)\|\le L_r$, and $\|\nabla_\theta r(s,a;\theta_1)-\nabla_\theta r(s,a;\theta_2)\|\le L_g\|\theta_1-\theta_2\|$.
--
--   Let $Q_\theta$ be the soft-optimal Q-function (the fixed point of the soft-Bellman operator), $V_\theta(s)=\log\sum_{a}\exp Q_\theta(s,a)$ the soft-optimal value, and $\pi_\theta=\mathrm{softmax}(Q_\theta)$ the soft-optimal policy. Then the map $\theta\mapsto\mathbb E_{s_0\sim\rho}[V_\theta(s_0)]$ is differentiable at every $\theta$, with gradient
--
--   $$
--   \nabla_\theta\,\mathbb E_{s_0\sim\rho}\big[V_\theta(s_0)\big]=\mathbb E_{\tau\sim\pi_\theta}\Big[\sum_{t\ge0}\gamma^t\,\nabla_\theta r(s_t,a_t;\theta)\Big],
--   $$
--
--   where the trajectory $\tau=(s_0,a_0,s_1,a_1,\dots)$ starts from $s_0\sim\rho$, takes actions $a_t\sim\pi_\theta(\cdot\mid s_t)$ and moves by $s_{t+1}\sim P(\cdot\mid s_t,a_t)$.
--
--   This is the second term of the gradient formula in Lemma 2, i.e. the combination of (64) and (65) in the supplementary proof: the soft value differentiates as the expected discounted reward gradient along the soft-optimal policy, with no contribution from the entropy term. Combined with the gradient of the expert term it yields both gradient formulas of Lemma 2.
--
--   **Formalization Note** The right-hand side is `polMean P γ ρ (optPolicy P γ r θ) (∇r)`, the discounted series $\sum_t\gamma^t\sum_{s,a}\Pr(s_t=s)\,\pi_\theta(a\mid s)\,\nabla_\theta r(s,a;\theta)$; differentiability is expressed with `HasGradientAt`.
-- source:
--   Zeng, Hong, Garcia, "Structural Estimation of Markov Decision Processes in High-Dimensional State Space with Finite-Time Guarantees", https://arxiv.org/abs/2210.01282, supplementary proof of Lemma 2, pp. 34-35, eqs. (62)-(65)

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_d6.hex_f5.Def_StructEstMDP_FiniteTime_Setting

open FoundationsML.ReinforcementLearning MeasureTheory

namespace StructEstMDP.FiniteTime

/-- The gradient of the soft-optimal value (proof of Lemma 2, (64)–(65), pp. 34–35): under
Assumption 3, `θ ↦ E_{s₀∼ρ}[V_θ(s₀)]` has gradient
`E_{τ∼π_θ}[∑_{t≥0} γᵗ ∇_θ r(s_t, a_t; θ)]` (trajectories started from `ρ`). -/
theorem gradient_optV {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [Nonempty A]
    (P : S → A → S → ℝ) (ρ : S → ℝ) (γ : ℝ)
    (hP : IsTransitionKernel P) (hρ : IsDist ρ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (Lr Lg : ℝ)
    (h3 : Assumption3 r Lr Lg) (θ : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt (fun θ' => ∑ s, ρ s * optV P γ r θ' s)
      (polMean P γ ρ (optPolicy P γ r θ) (fun x => gradient (r x.1 x.2) θ)) θ := by sorry

end StructEstMDP.FiniteTime

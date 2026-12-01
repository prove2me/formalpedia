-- Prove2me | Theorems.hex_71.hex_12.Thm_StructEstMDP_FiniteTime_optQ_lipschitz
-- name    : StructEstMDP.FiniteTime.optQ_lipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:59:32.429905+00:00
-- url     : https://prove2.me/theorems/7112dc0f-3f42-537f-aaf7-6fcf78df30e2
-- title:
--   Lemma 3 (20a): $|Q_{\theta_1}-Q_{\theta_2}|\le L_q\|\theta_1-\theta_2\|$ under Assumption 3
-- statement:
--   Let $\mathcal S,\mathcal A$ be finite nonempty sets, $P$ a transition kernel, $0\le\gamma<1$, and let the reward $r(s,a;\theta)$, $\theta\in\mathbb R^p$, satisfy Assumption 3: each $r(s,a;\cdot)$ is differentiable with $\|\nabla_\theta r(s,a;\theta)\|\le L_r$ (and $\nabla_\theta r$ is $L_g$-Lipschitz). Let $Q_\theta$ be the soft-optimal Q-function, the fixed point of the soft-Bellman operator $\Lambda_\theta$. Then for all $\theta_1,\theta_2\in\mathbb R^p$ and all $s\in\mathcal S$, $a\in\mathcal A$,
--   $$|Q_{\theta_1}(s,a)-Q_{\theta_2}(s,a)|\le L_q\,\|\theta_1-\theta_2\|,\qquad L_q=\frac{L_r}{1-\gamma}.$$
--
--   This is relation (20a) of Lemma 3, stated under Assumption 3 only (Assumptions 1 and 2 are not needed for it). It controls how fast the target $Q_{\theta_k}$ of the policy iterates moves when the reward parameter is updated, and is used in step (i) of (37) in the proof of Theorem 1.
-- source:
--   Zeng, Hong, Garcia, arXiv:2210.01282v3, p. 11, Lemma 3, eq. (20a), with L_q = L_r/(1-gamma) as in Lemma 6 (p. 19)

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_d6.hex_f5.Def_StructEstMDP_FiniteTime_Setting

open FoundationsML.ReinforcementLearning MeasureTheory

namespace StructEstMDP.FiniteTime

/-- (20a) of Lemma 3, p. 11, under Assumption 3 alone: the soft-optimal Q-function is
`L_q`-Lipschitz in the reward parameter, `|Q_{θ₁}(s,a) − Q_{θ₂}(s,a)| ≤ L_q ‖θ₁ − θ₂‖` with
`L_q = L_r/(1−γ)`. -/
theorem optQ_lipschitz {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (γ : ℝ)
    (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (Lr Lg : ℝ)
    (h3 : Assumption3 r Lr Lg) (θ₁ θ₂ : EuclideanSpace ℝ (Fin p)) (s : S) (a : A) :
    |optQ P γ r θ₁ s a - optQ P γ r θ₂ s a| ≤ Lr / (1 - γ) * ‖θ₁ - θ₂‖ := by sorry

end StructEstMDP.FiniteTime

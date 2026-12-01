-- Prove2me | Theorems.hex_50.hex_b4.Thm_StructEstMDP_FiniteTime_optQ_fixedPoint
-- name    : StructEstMDP.FiniteTime.optQ_fixedPoint
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:59:08.157067+00:00
-- url     : https://prove2.me/theorems/50b4d274-ac88-5a6d-9711-d607c216fea0
-- title:
--   The soft-optimal $Q_\theta$ is the unique fixed point of $\Lambda_\theta$
-- statement:
--   Let $\mathcal S$ and $\mathcal A$ be finite nonempty sets, $P(s'\mid s,a)$ a transition kernel, $0\le\gamma<1$, and $r(s,a;\theta)$ a reward depending on a parameter $\theta\in\mathbb R^p$. The soft-Bellman operator acts on functions $Q:\mathcal S\times\mathcal A\to\mathbb R$ by
--   $$\Lambda_\theta Q(s,a)=r(s,a;\theta)+\gamma\sum_{s'\in\mathcal S}P(s'\mid s,a)\log\sum_{b\in\mathcal A}e^{Q(s',b)} .$$
--   Let $Q_\theta$ denote the soft-optimal Q-function, chosen among the fixed points of $\Lambda_\theta$. Then:
--
--   1. $Q_\theta$ is a fixed point: $\Lambda_\theta Q_\theta=Q_\theta$;
--   2. it is the only one: every $Q$ with $\Lambda_\theta Q=Q$ equals $Q_\theta$.
--
--   Existence and uniqueness follow because $\Lambda_\theta$ is a $\gamma$-contraction for the sup norm $\|Q\|_\infty=\max_{s,a}|Q(s,a)|$, the log-sum-exp map being $1$-Lipschitz for that norm. This is the basic well-posedness fact behind the soft-optimal value $V_\theta(s)=\log\sum_a e^{Q_\theta(s,a)}$ and policy $\pi_\theta(a\mid s)\propto e^{Q_\theta(s,a)}$ used throughout the analysis of ML-IRL.
--
--   **Formalization Note** In the setting file, `optQ` is defined by `Classical.epsilon` among fixed points of `softBellman`; this theorem certifies that the choice is the genuine (unique) fixed point.
-- source:
--   Zeng, Hong, Garcia, arXiv:2210.01282v3, p. 4 eq. (1) and p. 5 eq. (5a)-(5b): Q_theta is the fixed point of the soft-Bellman operator

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_d6.hex_f5.Def_StructEstMDP_FiniteTime_Setting

open FoundationsML.ReinforcementLearning MeasureTheory

namespace StructEstMDP.FiniteTime

/-- The soft-optimal Q-function `Q_θ` is the unique fixed point of the soft-Bellman operator
`Λ_θ` (p. 4, (1) and (5a)): for a transition kernel `P` and `0 ≤ γ < 1`, `Λ_θ Q_θ = Q_θ`, and
every fixed point of `Λ_θ` equals `Q_θ`. -/
theorem optQ_fixedPoint {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℝ) (γ : ℝ)
    (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (θ : EuclideanSpace ℝ (Fin p)) :
    softBellman P γ r θ (optQ P γ r θ) = optQ P γ r θ ∧
      ∀ Q : S → A → ℝ, softBellman P γ r θ Q = Q → Q = optQ P γ r θ := by sorry

end StructEstMDP.FiniteTime

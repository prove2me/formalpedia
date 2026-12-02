-- Prove2me | Theorems.hex_7f.hex_d3.Thm_StructEstMDP_FiniteTime_gradLhat_lipschitz
-- name    : StructEstMDP.FiniteTime.gradLhat_lipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:26:02.952797+00:00
-- url     : https://prove2.me/theorems/7fd3c6b6-e17a-5980-acea-0bb5cddf045e
-- title:
--   Lemma 3 (20b): $\nabla\widehat L$ is $L_c$-Lipschitz (Assumption 3 and Lemma 5 only)
-- statement:
--   Let $\mathcal S,\mathcal A$ be finite nonempty sets, $P$ a transition kernel, $\rho$ an initial distribution, $0\le\gamma<1$, and let the reward $r(s,a;\theta)$, $\theta\in\mathbb R^p$, satisfy Assumption 3: $r(s,a;\cdot)$ is differentiable, $\|\nabla_\theta r(s,a;\theta)\|\le L_r$ and $\|\nabla_\theta r(s,a;\theta_1)-\nabla_\theta r(s,a;\theta_2)\|\le L_g\|\theta_1-\theta_2\|$. Let $\mathcal D$ be a nonempty finite dataset of trajectories and $\widehat L(\theta;\mathcal D)$ the surrogate likelihood (9).
--
--   Suppose $C_d>0$ is a constant as in Lemma 5: for all $w,w'\in\mathbb R^{\mathcal S\times\mathcal A}$ the state-action visitation measures of the softmax policies satisfy $\|d_w-d_{w'}\|_{TV}\le C_d\|w-w'\|$ (Frobenius norm). Then for all $\theta_1,\theta_2$,
--   $$\|\nabla_\theta\widehat L(\theta_1;\mathcal D)-\nabla_\theta\widehat L(\theta_2;\mathcal D)\|\le L_c\|\theta_1-\theta_2\|,\qquad L_c=\frac{2L_qL_rC_d\sqrt{|\mathcal S||\mathcal A|}}{1-\gamma}+\frac{2L_g}{1-\gamma},$$
--   with $L_q=L_r/(1-\gamma)$.
--
--   This is relation (20b) of Lemma 3, with the explicit constant of the supplementary proof, stated without Assumptions 1 and 2: the smoothness argument only uses Assumption 3 and the visitation-measure bound of Lemma 5. It is the smoothness of the surrogate likelihood that drives the ascent inequality (46) in the proof of Theorem 1.
-- source:
--   Zeng, Hong, Garcia, arXiv:2210.01282v3, p. 11, Lemma 3, eq. (20b); explicit constant L_c from the proof of Lemma 3 in the supplementary material (p. 35)

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_d6.hex_f5.Def_StructEstMDP_FiniteTime_Setting

open FoundationsML.ReinforcementLearning MeasureTheory

namespace StructEstMDP.FiniteTime

/-- (20b) of Lemma 3, p. 11, with the constants of p. 35, under Assumption 3 and the conclusion
of Lemma 5: for every constant `C_d` with `‖d_w − d_{w'}‖_TV ≤ C_d ‖w − w'‖`, the gradient of
`L̂(·; D)` is `L_c`-Lipschitz with `L_c = 2 L_q L_r C_d √(|S|·|A|)/(1−γ) + 2 L_g/(1−γ)`,
`L_q = L_r/(1−γ)`. -/
theorem gradLhat_lipschitz {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [Nonempty A]
    (P : S → A → S → ℝ) (ρ : S → ℝ) (γ : ℝ)
    (hP : IsTransitionKernel P) (hρ : IsDist ρ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (Lr Lg : ℝ)
    (h3 : Assumption3 r Lr Lg)
    {m : ℕ} (D : Fin m → Traj S A) (hm : 0 < m)
    (Cd : ℝ) (hCd0 : 0 < Cd)
    (hCd : ∀ w w' : S → A → ℝ,
      tvDist (visitation P γ ρ (softmax w)) (visitation P γ ρ (softmax w')) ≤
        Cd * frobNorm (w - w'))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin p)) :
    ‖gradient (Lhat P γ ρ r D) θ₁ - gradient (Lhat P γ ρ r D) θ₂‖ ≤
      (2 * (Lr / (1 - γ)) * Lr * Cd * Real.sqrt (Fintype.card S * Fintype.card A) / (1 - γ)
        + 2 * Lg / (1 - γ)) * ‖θ₁ - θ₂‖ := by sorry

end StructEstMDP.FiniteTime

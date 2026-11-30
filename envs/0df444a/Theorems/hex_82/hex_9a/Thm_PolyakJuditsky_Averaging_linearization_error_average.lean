-- Prove2me | Theorems.hex_82.hex_9a.Thm_PolyakJuditsky_Averaging_linearization_error_average
-- name    : PolyakJuditsky.Averaging.linearization_error_average
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:11:17.057605+00:00
-- url     : https://prove2.me/theorems/829a0eec-3b30-5e07-ab7a-29882e507ff9
-- title:
--   Deterministic linearisation step: $\sqrt t(\bar\Delta^1_t-\bar\Delta_t)\to0$ from summability
-- statement:
--   Let $x_0,x^*\in\mathbb R^N$, $R:\mathbb R^N\to\mathbb R^N$, a deterministic sequence $\xi_1,\xi_2,\dots\in\mathbb R^N$, a matrix $G$ all of whose eigenvalues have positive real part, and steps $\gamma_t$ satisfying condition (4) ($\gamma_t>0$ for $t\ge1$, $\gamma_t\to0$, $(\gamma_t-\gamma_{t+1})/\gamma_t=o(\gamma_t)$). Let $x_t=x_{t-1}-\gamma_t(R(x_{t-1})+\xi_t)$, $\Delta_t=x_t-x^*$, and let $\Delta^1_t$ be the linearised recursion $\Delta^1_0=\Delta_0$, $\Delta^1_t=\Delta^1_{t-1}-\gamma_t(G\Delta^1_{t-1}+\xi_t)$, with averages $\bar\Delta_t=\frac1t\sum_{i<t}\Delta_i$, $\bar\Delta^1_t=\frac1t\sum_{i<t}\Delta^1_i$. Assume
--
--   1. $|R(x)-G(x-x^*)|\le K_1|x-x^*|^{1+\lambda}$ whenever $|x-x^*|\le\varepsilon$, for some $K_1$ and $\varepsilon>0$;
--   2. $x_t\to x^*$;
--   3. $\sum_t|\Delta_t|^{1+\lambda}(t+1)^{-1/2}<\infty$.
--
--   Then
--
--   $$\sqrt t\,(\bar\Delta^1_t-\bar\Delta_t)\to0 .$$
--
--   This is the pathwise core of Part 4 of the proof of Theorem 2 (p. 851): the difference $\Delta^1_t-\Delta_t$ solves the linear recursion (A8) driven by the linearisation errors $G\Delta_{t-1}-R(x_{t-1})$, so Lemma 2 and the Kronecker lemma apply.
-- source:
--   B. T. Polyak, A. B. Juditsky, Acceleration of stochastic approximation by averaging, SIAM J. Control Optim. 30(4) (1992) 838-855, https://doi.org/10.1137/0330046, proof of Theorem 2, Part 4, p. 851; Lemma 2, p. 846

import Mathlib
import Definitions.hex_33.hex_28.Def_PolyakJuditsky_Averaging_Model
import Definitions.hex_c5.hex_70.Def_PolyakJuditsky_Averaging_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
namespace PolyakJuditsky.Averaging

theorem linearization_error_average {N : ℕ} (x₀ xstar : EuclideanSpace ℝ (Fin N)) (γ : ℕ → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (ξ : ℕ → EuclideanSpace ℝ (Fin N)) (G : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ)
    (hG : EigenRePos G) (hγ : StepCondition4 γ)
    (hlin : ∃ K₁ ε : ℝ, 0 < ε ∧ ∀ x, ‖x - xstar‖ ≤ ε →
      ‖R x - matApply G (x - xstar)‖ ≤ K₁ * ‖x - xstar‖ ^ (1 + lam))
    (hconv : Tendsto (detIterate x₀ γ R ξ) atTop (𝓝 xstar))
    (hsum : Summable (fun t : ℕ => ‖detIterate x₀ γ R ξ t - xstar‖ ^ (1 + lam) *
      ((t + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))) :
    Tendsto (fun t : ℕ => Real.sqrt t • (detAverage (x₀ - xstar) γ (matApply G) ξ t
      - (detAverage x₀ γ R ξ t - xstar))) atTop (𝓝 0) := by sorry

end PolyakJuditsky.Averaging

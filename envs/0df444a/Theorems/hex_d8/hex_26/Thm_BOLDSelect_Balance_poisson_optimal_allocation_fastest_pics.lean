-- Prove2me | Theorems.hex_d8.hex_26.Thm_BOLDSelect_Balance_poisson_optimal_allocation_fastest_pics
-- name    : BOLDSelect.Balance.poisson_optimal_allocation_fastest_pics
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T14:22:22.791603+00:00
-- url     : https://prove2.me/theorems/d826d8df-9673-5cb0-a381-6c668781339c
-- title:
--   Poisson: the allocation solving (5)-(6) gives the fastest PICS decay among allocations $N/n\to\beta$
-- statement:
--   **For Poisson outputs, the allocation satisfying the optimality conditions (5)–(6) gives the fastest exponential decay of the probability of incorrect selection.**
--
--   Consider $M$ Poisson systems. The observations $W_{x,k}\sim\mathrm{Poisson}(\lambda_x)$ are mutually independent, every $\lambda_x>0$, and system $x^*$ is the unique best: $\lambda_x<\lambda_{x^*}$ for all $x\ne x^*$. For an allocation $\gamma$ with positive entries, let $U_x(\gamma)$ be the weighted geometric mean
--   $$U_x(\gamma)=\exp\Big(\frac{\gamma_{x^*}\log\lambda_{x^*}+\gamma_x\log\lambda_x}{\gamma_{x^*}+\gamma_x}\Big),$$
--   let $\Lambda^*_\lambda(u)=u\log\frac u\lambda-u+\lambda$ be the Poisson rate function, and set
--   $$E(\gamma)=\min_{x\ne x^*}\Big[\gamma_{x^*}\Lambda^*_{\lambda_{x^*}}(U_x(\gamma))+\gamma_x\Lambda^*_{\lambda_x}(U_x(\gamma))\Big].$$
--   $E(\gamma)$ is the objective $\Gamma(\gamma;\mu)=\min_x\Gamma_x$ of problem (2) for Poisson outputs. Each $\Gamma_x$ is given by (4), and its minimizing $u$ is $U_x(\gamma)$.
--
--   Let $q$ be a probability vector with positive entries that satisfies the optimality conditions of the paper in Poisson form, with $U_x=U_x(q)$:
--
--   1. the total balance condition (5): $\displaystyle\sum_{x\ne x^*}\frac{\Lambda^*_{\lambda_{x^*}}(U_x)}{\Lambda^*_{\lambda_x}(U_x)}=1$;
--   2. the individual balance condition (6): the pairwise rates $q_{x^*}\Lambda^*_{\lambda_{x^*}}(U_x)+q_x\Lambda^*_{\lambda_x}(U_x)$, $x\ne x^*$, are all equal.
--
--   Let $\beta$ be any other probability vector with positive entries, and let the sample counts satisfy $N^n_x/n\to q_x$ and $N'^n_x/n\to\beta_x$. Let $\mathrm{IS}_n$ and $\mathrm{IS}'_n$ be the events of incorrect selection under the two allocations. Then
--   $$-\frac1n\log P(\mathrm{IS}_n)\to E(q),\qquad -\frac1n\log P(\mathrm{IS}'_n)\to E(\beta),\qquad E(\beta)\le E(q).$$
--
--   This is the statement on pp. 3369–3370 that the solution $\alpha^*$ of (2), characterized by (5)–(6), is the static allocation under which the probability of incorrect selection in (1) decays fastest. Here it is proved for Poisson outputs, one of the families on p. 3372.
--
--   **Formalization Note.** The Poisson$(\lambda)$ law on $\mathbb R$ is the pushforward of `poissonMeasure` along $\mathbb N\to\mathbb R$. The map $U$ is passed as a function together with its defining equation, and $E$ is introduced by a `let` and written as an infimum over `{x // x ≠ xstar}`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, pp. 3369-3370: eq. (1), the convex program (2) whose solution alpha* is the optimal static allocation, Gamma(alpha; mu) = min_x Gamma_x with (4), and the optimality conditions (5)-(6); instantiated for Poisson outputs (p. 3372)

import Theorems.hex_a4.hex_7c.Thm_BOLDSelect_Balance_poisson_pics_rate
import Theorems.hex_ff.hex_73.Thm_BOLDSelect_Balance_balance_conditions_optimal
import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem poisson_optimal_allocation_fastest_pics {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (lam : Fin M → ℝ) (hlam : ∀ x, 0 < lam x)
    (hF : ∀ x, F x = (poissonMeasure (lam x).toNNReal).map (Nat.cast : ℕ → ℝ))
    (xstar : Fin M) (hne : ∃ x, x ≠ xstar) (hxstar : ∀ x, x ≠ xstar → lam x < lam xstar)
    (U : (Fin M → ℝ) → Fin M → ℝ)
    (hU : ∀ γ x, U γ x = Real.exp ((γ xstar * Real.log (lam xstar) + γ x * Real.log (lam x)) /
      (γ xstar + γ x)))
    (q : Fin M → ℝ) (hq : ∀ x, 0 < q x) (hq1 : ∑ x, q x = 1)
    (h5 : ∑ x ∈ Finset.univ.erase xstar,
      (U q x * Real.log (U q x / lam xstar) - U q x + lam xstar) /
        (U q x * Real.log (U q x / lam x) - U q x + lam x) = 1)
    (h6 : ∀ y z, y ≠ xstar → z ≠ xstar →
      q xstar * (U q y * Real.log (U q y / lam xstar) - U q y + lam xstar) +
          q y * (U q y * Real.log (U q y / lam y) - U q y + lam y) =
        q xstar * (U q z * Real.log (U q z / lam xstar) - U q z + lam xstar) +
          q z * (U q z * Real.log (U q z / lam z) - U q z + lam z))
    (β : Fin M → ℝ) (hβ : ∀ x, 0 < β x) (hβ1 : ∑ x, β x = 1)
    (N N' : Fin M → ℕ → ℕ)
    (hN : ∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (q x)))
    (hN' : ∀ x, Tendsto (fun n : ℕ => (N' x n : ℝ) / n) atTop (𝓝 (β x))) :
    let E : (Fin M → ℝ) → ℝ := fun γ => ⨅ x : {x : Fin M // x ≠ xstar},
      (γ xstar * (U γ x * Real.log (U γ x / lam xstar) - U γ x + lam xstar) +
        γ x * (U γ x * Real.log (U γ x / lam x) - U γ x + lam x))
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ j ∈ Finset.range (N xstar n), W xstar j ω) / N xstar n ≤
          (∑ j ∈ Finset.range (N x n), W x j ω) / N x n}) / n) atTop (𝓝 (E q)) ∧
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ j ∈ Finset.range (N' xstar n), W xstar j ω) / N' xstar n ≤
          (∑ j ∈ Finset.range (N' x n), W x j ω) / N' x n}) / n) atTop (𝓝 (E β)) ∧
    E β ≤ E q := by sorry

end BOLDSelect.Balance

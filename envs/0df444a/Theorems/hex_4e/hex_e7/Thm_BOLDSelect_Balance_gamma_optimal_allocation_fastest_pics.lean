-- Prove2me | Theorems.hex_4e.hex_e7.Thm_BOLDSelect_Balance_gamma_optimal_allocation_fastest_pics
-- name    : BOLDSelect.Balance.gamma_optimal_allocation_fastest_pics
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T14:15:23.863303+00:00
-- url     : https://prove2.me/theorems/4ee796d6-8073-515f-a2bf-e194981f98ab
-- title:
--   Gamma: the allocation solving (5)-(6) gives the fastest PICS decay among allocations $N/n\to\beta$
-- statement:
--   **For gamma outputs, the allocation satisfying the optimality conditions (5)–(6) gives the fastest exponential decay of the probability of incorrect selection.**
--
--   Consider $M$ gamma systems. The observations $W_{x,k}$ are mutually independent, and $W_{x,k}$ is gamma distributed with shape $k_x>0$ and mean $\mu_x>0$. System $x^*$ is the unique best: $\mu_x<\mu_{x^*}$ for all $x\ne x^*$. For an allocation $\gamma$ with positive entries, write
--   $$U_x(\gamma)=\frac{\gamma_{x^*}k_{x^*}+\gamma_xk_x}{\gamma_{x^*}k_{x^*}/\mu_{x^*}+\gamma_xk_x/\mu_x},\qquad \varphi(s)=s-1-\log s,$$
--   $$E(\gamma)=\min_{x\ne x^*}\Big[\gamma_{x^*}k_{x^*}\,\varphi\Big(\tfrac{U_x(\gamma)}{\mu_{x^*}}\Big)+\gamma_xk_x\,\varphi\Big(\tfrac{U_x(\gamma)}{\mu_x}\Big)\Big].$$
--   $E(\gamma)$ is the objective $\Gamma(\gamma;\mu)=\min_x\Gamma_x$ of problem (2) for gamma outputs. Each $\Gamma_x$ is given by (4), where the minimizing $u$ is the weighted harmonic mean $U_x(\gamma)$.
--
--   Let $q$ be a probability vector with positive entries that satisfies the optimality conditions of the paper in gamma form:
--
--   1. the total balance condition (5), $\displaystyle\sum_{x\ne x^*}\frac{k_{x^*}\varphi(U_x/\mu_{x^*})}{k_x\varphi(U_x/\mu_x)}=1$, with $U_x=U_x(q)$;
--   2. the individual balance condition (6): all the pairwise rates $q_{x^*}k_{x^*}\log(\mu_{x^*}/U_x)+q_xk_x\log(\mu_x/U_x)$, $x\ne x^*$, are equal.
--
--   Let $\beta$ be any other probability vector with positive entries, and let the sample counts satisfy $N^n_x/n\to q_x$ and $N'^n_x/n\to\beta_x$. Let $\mathrm{IS}_n$ and $\mathrm{IS}'_n$ be the events of incorrect selection under the two allocations. Then
--   $$-\frac1n\log P(\mathrm{IS}_n)\to E(q),\qquad -\frac1n\log P(\mathrm{IS}'_n)\to E(\beta),\qquad E(\beta)\le E(q).$$
--
--   This is the statement on pp. 3369–3370 that the solution $\alpha^*$ of (2), characterized by (5)–(6), is the static allocation under which the probability of incorrect selection in (1) decays fastest. Here it is proved for gamma outputs, which include exponential outputs ($k_x=1$).
--
--   **Formalization Note.** The gamma law with shape $k$ and mean $\mu$ is `gammaMeasure k (k / μ)`. The exponent $E$ is introduced by a `let` and written as an infimum over `{x // x ≠ xstar}`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, pp. 3369-3370: eq. (1), the convex program (2) whose solution alpha* is the optimal static allocation, Gamma(alpha; mu) = min_x Gamma_x with (4), and the optimality conditions (5)-(6); instantiated for gamma (including exponential) outputs (p. 3372)

import Theorems.hex_a4.hex_d4.Thm_BOLDSelect_Balance_gamma_pics_rate
import Theorems.hex_9e.hex_4d.Thm_BOLDSelect_Balance_gamma_closed_form_balance_optimal
import Theorems.hex_b2.hex_67.Thm_BOLDSelect_Balance_rateI_gamma

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem gamma_optimal_allocation_fastest_pics {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (k μ : Fin M → ℝ) (hk : ∀ x, 0 < k x) (hμ : ∀ x, 0 < μ x)
    (hF : ∀ x, F x = gammaMeasure (k x) (k x / μ x))
    (xstar : Fin M) (hne : ∃ x, x ≠ xstar) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (q : Fin M → ℝ) (hq : ∀ x, 0 < q x) (hq1 : ∑ x, q x = 1)
    (U : Fin M → ℝ) (hU : ∀ x, U x = (q xstar * k xstar + q x * k x) /
      (q xstar * k xstar / μ xstar + q x * k x / μ x))
    (h5 : ∑ x ∈ Finset.univ.erase xstar,
      k xstar * (U x / μ xstar - 1 - Real.log (U x / μ xstar)) /
        (k x * (U x / μ x - 1 - Real.log (U x / μ x))) = 1)
    (h6 : ∀ y z, y ≠ xstar → z ≠ xstar →
      q xstar * k xstar * Real.log (μ xstar / U y) + q y * k y * Real.log (μ y / U y) =
      q xstar * k xstar * Real.log (μ xstar / U z) + q z * k z * Real.log (μ z / U z))
    (β : Fin M → ℝ) (hβ : ∀ x, 0 < β x) (hβ1 : ∑ x, β x = 1)
    (N N' : Fin M → ℕ → ℕ)
    (hN : ∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (q x)))
    (hN' : ∀ x, Tendsto (fun n : ℕ => (N' x n : ℝ) / n) atTop (𝓝 (β x))) :
    let E : (Fin M → ℝ) → ℝ := fun γ => ⨅ x : {x : Fin M // x ≠ xstar},
      (γ xstar * (k xstar * ((γ xstar * k xstar + γ x * k x) /
            (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ xstar - 1 -
            Real.log ((γ xstar * k xstar + γ x * k x) /
              (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ xstar))) +
        γ x * (k x * ((γ xstar * k xstar + γ x * k x) /
            (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ x - 1 -
            Real.log ((γ xstar * k xstar + γ x * k x) /
              (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ x))))
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ j ∈ Finset.range (N xstar n), W xstar j ω) / N xstar n ≤
          (∑ j ∈ Finset.range (N x n), W x j ω) / N x n}) / n) atTop (𝓝 (E q)) ∧
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ j ∈ Finset.range (N' xstar n), W xstar j ω) / N' xstar n ≤
          (∑ j ∈ Finset.range (N' x n), W x j ω) / N' x n}) / n) atTop (𝓝 (E β)) ∧
    E β ≤ E q := by sorry

end BOLDSelect.Balance

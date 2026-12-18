-- Prove2me | Theorems.hex_4c.hex_d4.Thm_StationaryBipMatching_cmp_phi_bound
-- name    : StationaryBipMatching.cmp_phi_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:06:33.670772+00:00
-- url     : https://prove2.me/theorems/4cd40ac7-73ba-5622-be2c-85e83d6eaa10
-- title:
--   $\Phi_j \le 1/e - \zeta_0$ under the LP constraints (Lemma 3.11, analytic part)
-- statement:
--   There are universal constants $\zeta_0 > 0$ and $\delta > 0$ with the following property. Take rates $\lambda_i, \mu_i, \gamma_k > 0$, kept edges $E$, and $0 < \varepsilon' < \delta$. Take nonnegative $x_{i,k}$ and $x_{i,a}$ satisfying:
--   1. $x_{i,a} + \sum_{k : (i,k) \in E} x_{i,k} \le \lambda_i$;
--   2. $\sum_{i \in H,\,(i,k)\in E} x_{i,k} \le \gamma_k\big(1 - e^{-\sum_{i \in H}\lambda_i/\mu_i}\big)$ for every $k$ and every $H$;
--   3. $(1-\varepsilon')\,x_{i,a}/\mu_i \le x_{i,k}/\gamma_k \le x_{i,a}/\mu_i$ for every $(i,k) \in E$;
--   4. $\sum_{i : (i,k)\in E} x_{i,k}/\gamma_k \ge 1 - 2\varepsilon'$ for every $k$ that has a kept edge.
--
--   Then every online type $j$ with a kept edge satisfies
--   $$\Phi_j = e^{-A_j}\big(1 - c(A_j/2)\,Y_j\big) \le \frac1e - \zeta_0.$$
--
--   The proof is a dichotomy on $A_j$. If $A_j \ge 1 + \kappa_1$, the bound follows from $e^{-A_j}$ alone. Otherwise, Claim 3.17 shows that types with $\Gamma_i \ge \eta\mu_i$ carry a constant part of $A_j$. For such a type, the neighbours $k$ either have much $\mathrm{TOP}$ load outside $N_j$, or they share a core set of fast types with $j$ (Appendix D.7.1). Either way $Y_j$ is bounded below by a universal constant.
-- source:
--   AmaniHamedani, Aouad, Pollner, Saberi, Improved Approximations for Stationary Bipartite Matching: Beyond Probabilistic Independence, arXiv:2411.08218v1, Lemma 3.11 (p. 15), Claim 3.17 (p. 20, proof in Appendix D.5), Definition 3.19 and the core set of Appendix D.7.1 (pp. 22, 40)

import Definitions.hex_bf.hex_97.Def_StationaryBipMatching_CMPSlot

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- Robust Lemma 3.11, analytic part: under the LP hypotheses on the kept edges, the limit
bound `Φ_j` on the probability that `j` finds no kept neighbour is at most `1/e - ζ₀`. -/
theorem cmp_phi_bound : ∃ ζ₀ δ : ℝ, 0 < ζ₀ ∧ 0 < δ ∧
    ∀ (m k : ℕ) (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop)
      (x : Fin m → Fin k → ℝ) (xa : Fin m → ℝ) (ε' : ℝ),
      (∀ i, 0 < lam i) → (∀ i, 0 < mu i) → (∀ j, 0 < gam j) →
      0 < ε' → ε' < δ →
      (∀ i j, 0 ≤ x i j) → (∀ i, 0 ≤ xa i) →
      (∀ i, xa i + ∑ j ∈ Finset.univ.filter (fun j => E i j), x i j ≤ lam i) →
      (∀ j (H : Finset (Fin m)), ∑ i ∈ H.filter (fun i => E i j), x i j ≤
        gam j * (1 - Real.exp (-(∑ i ∈ H, lam i / mu i)))) →
      (∀ i j, E i j → (1 - ε') * (xa i / mu i) ≤ x i j / gam j ∧ x i j / gam j ≤ xa i / mu i) →
      (∀ j, (∃ i, E i j) →
        1 - 2 * ε' ≤ ∑ i ∈ Finset.univ.filter (fun i => E i j), x i j / gam j) →
      ∀ j, (∃ i, E i j) → cmpPhi lam mu gam E j ≤ 1 / Real.exp 1 - ζ₀ := by sorry

end StationaryBipMatching

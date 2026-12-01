-- Prove2me | Theorems.hex_bf.hex_df.Thm_BOLDSelect_Balance_proportions_converge_of_limit_conditions
-- name    : BOLDSelect.Balance.proportions_converge_of_limit_conditions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:10:02.711153+00:00
-- url     : https://prove2.me/theorems/bfdffa4b-a085-5fb3-b8e3-80a57bf2f4b6
-- title:
--   Sampling proportions converge when limit optimality conditions have a unique solution
-- statement:
--   This is a deterministic convergence principle for sampling proportions. If the proportions stay bounded away from zero, the parameter estimates converge, and a finite family of continuous "optimality conditions" holds in the limit and pins down a unique allocation, then the proportions converge to that allocation.
--
--   Let $N^n_x\in\mathbb N$ be sample counts with $\sum_xN^n_x=n$, and let $\theta^n\to\mu$ be parameter estimates. Assume there are constants $c_x>0$ with $c_x n\le N^n_x$ for all large $n$. Let $(C_j)_{j\in J}$ be real functions of a proportion vector $p$ and a parameter vector $\theta$ such that:
--
--   1. $C_j(N^n/n,\theta^n)\to1$ as $n\to\infty$, for every $j$;
--   2. each $C_j$ is jointly continuous at every point $(q,\mu)$ with $q$ positive;
--   3. at most one positive vector $q$ with $\sum_xq_x=1$ satisfies $C_j(q,\mu)=1$ for all $j$.
--
--   Then there is such a vector $\alpha$, and
--
--   $$
--   \frac{N^n}{n}\longrightarrow\alpha .
--   $$
--
--   This is the deterministic core of the claim that BOLD learns the optimal static allocation (p. 3373 of the source). Theorems 3–4 provide the conditions $C_j\to1$ (total and individual balance, (12)–(13)), Theorem 2 gives the lower bound $c_xn\le N^n_x$, consistency gives $\theta^n\to\mu$, and uniqueness of the solution of (5)–(6) gives condition 3.
--
--   **Formalization Note** The proportion vector is `fun x => (N n x : ℝ) / n`; continuity is `ContinuousAt` of the uncurried map on `(Fin M → ℝ) × (Fin M → ℝ)`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3-4: Theorems 2-4 (p. 3374) and the claim that the optimal static allocation is learned by BOLD (p. 3373); optimality conditions (5)-(6), pp. 3370-3371.

import Mathlib

open Finset Filter Topology

namespace BOLDSelect.Balance

theorem proportions_converge_of_limit_conditions {M : ℕ} {J : Type*}
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (μ : Fin M → ℝ)
    (hsum : ∀ n, ∑ x, N n x = n) (c : Fin M → ℝ) (hc : ∀ x, 0 < c x)
    (hlow : ∀ᶠ n in atTop, ∀ x, c x * n ≤ N n x)
    (hθ : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (μ x)))
    (C : J → (Fin M → ℝ) → (Fin M → ℝ) → ℝ)
    (hC : ∀ j, Tendsto (fun n => C j (fun x => (N n x : ℝ) / n) (θ n)) atTop (𝓝 1))
    (hcont : ∀ j, ∀ q : Fin M → ℝ, (∀ x, 0 < q x) →
      ContinuousAt (fun pθ : (Fin M → ℝ) × (Fin M → ℝ) => C j pθ.1 pθ.2) (q, μ))
    (huniq : ∀ α β : Fin M → ℝ, ((∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧ ∀ j, C j α μ = 1) →
      ((∀ x, 0 < β x) ∧ ∑ x, β x = 1 ∧ ∀ j, C j β μ = 1) → α = β) :
    ∃ α : Fin M → ℝ, ((∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧ ∀ j, C j α μ = 1) ∧
      Tendsto (fun n => fun x => (N n x : ℝ) / n) atTop (𝓝 α) := by sorry

end BOLDSelect.Balance

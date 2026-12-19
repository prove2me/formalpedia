-- Prove2me | Theorems.hex_c6.hex_e1.Thm_MixedPB_theorem_3_log_condition_constant_optimal
-- name    : MixedPB.theorem_3_log_condition_constant_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:32:34.585338+00:00
-- url     : https://prove2.me/theorems/c6e17166-2e08-5b7f-8c14-eeaba951327f
-- title:
--   The log condition of Theorem 3 fails above $(k-1)(1-e^{-1/(k-1)})$
-- statement:
--   **The constant $(k-1)(1-e^{-1/(k-1)})$ is the best the log condition of Theorem 3 can give.**
--
--   For an integer $k\ge1$ and $0<\gamma\le1$, consider the analytic condition used to prove $\gamma\,\alpha_E$-budget EJR+ up to $k$ projects for Greedy followed by MES with Equal-Split pre-allocation:
--
--   $$
--   \text{(C)}\qquad u\;\le\;1-a+a\ln a\quad\text{for all } u>0 \text{ with } ku\le\gamma,\ \text{where } a=\gamma-(k-1)u .
--   $$
--
--   Let $k\ge2$ and $\gamma_k=(k-1)\bigl(1-e^{-1/(k-1)}\bigr)$. For every $\gamma$ with $\gamma_k<\gamma\le1$, condition (C) **fails**: there is $u>0$ with $ku\le\gamma$ and
--   $$
--   1-a+a\ln a<u,\qquad a=\gamma-(k-1)u .
--   $$
--
--   Since (C) holds at $\gamma=\gamma_k$, $\gamma_k$ is exactly the largest factor the log-condition form of Theorem 3 yields for $k\ge2$. In particular, $1-1/e$ is the limit of this method for $k=2$. Improving the factor further requires additional structure of the Greedy and MES outcomes beyond the subgroup peeling argument. (For $k=1$, (C) reduces to $2\gamma\le1+\gamma\ln\gamma$, with largest solution $\gamma^*\approx0.3178$.)
--
--   **Formalization Note** The statement is purely analytic: it quantifies over real $\gamma$ and asserts the existence of the witness $u$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects); analytic condition of the log-condition form of Theorem 3.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

namespace MixedPB

theorem theorem_3_log_condition_constant_optimal (k : ℕ) (hk : 2 ≤ k) (γ : ℝ)
    (hγ : ((k : ℝ) - 1) * (1 - Real.exp (-1 / ((k : ℝ) - 1))) < γ) (hγ1 : γ ≤ 1) :
    ∃ u : ℝ, 0 < u ∧ (k : ℝ) * u ≤ γ ∧
      1 - (γ - ((k : ℝ) - 1) * u) +
        (γ - ((k : ℝ) - 1) * u) * Real.log (γ - ((k : ℝ) - 1) * u) < u := by sorry

end MixedPB

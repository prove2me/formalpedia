-- Prove2me | Theorems.hex_cf.hex_10.Thm_MultidimBFM_cd_three_split
-- name    : MultidimBFM.cd_three_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:13:21.641067+00:00
-- url     : https://prove2.me/theorems/cf1050aa-2592-5a8d-adf2-f5a9de1dc0c8
-- title:
--   Constrained demand answers split into feasible pieces (superadditive costs, §8.1)
-- statement:
--   This is the step of Theorem 8.1 (§8.1) that holds for superadditive costs: it splits the answer of one constrained demand query into at most two feasible pieces.
--
--   **Setting.** Let $v$ be a monotone XOS valuation on the items $U=\{0,\dots,n-1\}$. Let $c(S)=\sum_i c_i(S\cap G_i)$ be the total cost of a profile in which every $c_i$ is a normalized, monotone and superadditive cost function of player $i$. Fix a budget $B\ge 0$, a price $\kappa>0$, a target $\mathrm{Val}$ and a set $A\subseteq U$ in which every single item is affordable, $c(\{e\})\le B$ for all $e\in A$. Write
--
--   $$V^*(A)=\max\{v(S): S\subseteq A,\ c(S)\le B\}.$$
--
--   Let $S$ be a constrained demand set,
--
--   $$S\in\arg\max\{v(T)-\kappa\,c(T): T\subseteq A,\ v(T)\le \mathrm{Val}\}.$$
--
--   **Claim.** If $V^*(A)\le\mathrm{Val}$, then some $T\subseteq S$ satisfies $c(T)\le B$ together with
--
--   $$v(T)\ \ge\ V^*(A)-\kappa B\qquad\text{or}\qquad v(T)\ >\ \tfrac{\kappa B}{2}.$$
--
--   **Use.** Take $\kappa=\tfrac{2\,\mathrm{Val}}{3B}$ and $\mathrm{Val}\in[V^*(A),(1+\delta)V^*(A)]$. Then either alternative gives $v(T)\ge V^*(A)/(3(1+\delta))$, which is the polynomial-time $3(1+\delta)$-approximation of $V^*$ with a constrained demand oracle. The refinement to $2+\varepsilon$ that §8.1 prints additionally needs $c(T\cup\{e\})\le c(T)+c(e)$, i.e. subadditive costs.
-- source:
--   Multidimensional Budget-Feasible Mechanism Design (mission resource), §8.1, proof of Theorem 8.1, first paragraph of p. 36 (the factor-3 step)

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs

namespace MultidimBFM

theorem cd_three_split {n k : ℕ} (owner : Fin n → Fin k) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (hsup : ∀ i, IsSuperadditive (c i))
    (v : Finset (Fin n) → ℝ) (hxos : CompDesignBFM.IsXOS v) (hmono : IsMonotone v)
    (B κ Val : ℝ) (hB : 0 ≤ B) (hκ : 0 < κ) (A S : Finset (Fin n))
    (hA : ∀ e ∈ A, totalCost owner c {e} ≤ B)
    (hS : IsCDemandMax owner v c A κ Val S) (hVal : vStar owner v B c A ≤ Val) :
    ∃ T ⊆ S, totalCost owner c T ≤ B ∧
      (vStar owner v B c A - κ * B ≤ v T ∨ κ * B < 2 * v T) := by sorry

end MultidimBFM

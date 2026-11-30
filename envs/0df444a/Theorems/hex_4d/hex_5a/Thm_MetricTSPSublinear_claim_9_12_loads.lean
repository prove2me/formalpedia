-- Prove2me | Theorems.hex_4d.hex_5a.Thm_MetricTSPSublinear_claim_9_12_loads
-- name    : MetricTSPSublinear.claim_9_12_loads
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:45:23.010312+00:00
-- url     : https://prove2.me/theorems/4d5a0931-99eb-5b47-9a85-9c0e633349f8
-- title:
--   Claim 9.12: load identities (19) and the merge-tree weight bound
-- statement:
--   The load identities (19) and the weight bound in the proof of **Claim 9.12** of Azarmehr–Behnezhad. The proof reads: "Replacing cuts by their complements when necessary, assume $z\notin A$ whenever $y_A>0$. Then, by (17) and (18) it holds that $h_u=\sum_{A:u\in A}y_A$, and $g_{uv}=\sum_{A:u,v\in A}y_A$. Therefore, we have $0\le g_{uv}\le\min\{h_u,h_v\}$ (19)." Later it continues: "$w(C)=\sum_{u\neq z}h_u-\sum_{(u,v)\in R}g_{uv}=\sum_Ay_A\big(|A|-|R[A]|\big)\ge\sum_Ay_A$, where the last inequality holds since $|R[A]|\le|A|-1$."
--
--   **Setting.**
--
--   1. $V$ is a finite set of terminals with a fixed terminal $z$.
--   2. $y$ assigns a weight $y_A\ge0$ to every cut $A\subseteq V$, with $z\notin A$ whenever $y_A\neq0$.
--   3. The pairwise loads (17) are
--   $$\rho(u,v)=\sum_{A:\,|A\cap\{u,v\}|=1}y_A .$$
--   4. The depths are $h_u=\rho(z,u)$, and the Gromov products (18) are $g_{uv}=\tfrac12\big(\rho(z,u)+\rho(z,v)-\rho(u,v)\big)$.
--   5. $R$ is a set of ordered pairs (the edges of the maximum spanning tree). Every cut with $y_A\neq0$ satisfies $|R[A]|\le|A|-1$, where $R[A]$ is the set of pairs with both endpoints in $A$.
--
--   **Claim.**
--
--   1. $h_u=\sum_{A\ni u}y_A$ for every $u$.
--   2. $g_{uv}=\sum_{A\ni u,v}y_A$ for all $u,v$.
--   3. $0\le g_{uv}\le\min\{h_u,h_v\}$, which is inequality (19).
--   4. The weight bound
--   $$\sum_Ay_A\le\sum_{u\neq z}h_u-\sum_{(u,v)\in R}g_{uv}.$$
--
--   The right-hand side of item 4 is the weight of the merge tree $C$ constructed in Claim 9.12. Item 3 makes its edge weights nonnegative. The published `claim_9_12` states only the resulting existence of a dominated Steiner tree of weight at least $\sum_Ay_A$.
--
--   **Formalization Note** Cuts are arbitrary finsets of `V`, and $R$ is a `Finset (V × V)`. The forest condition on $R$ is assumed only for cuts of nonzero weight.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.4, eqs. (17)-(19) and the proof of Claim 9.12 (pp.43-44)

import Mathlib

namespace MetricTSPSublinear

theorem claim_9_12_loads {V : Type} [Fintype V] [DecidableEq V] (z : V) (y : Finset V → ℝ) (ρ : V → V → ℝ)
    (hy : ∀ A, 0 ≤ y A) (hz : ∀ A, y A ≠ 0 → z ∉ A)
    (hρ : ∀ u v, ρ u v = ∑ A, if (u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A) then y A else 0)
    (R : Finset (V × V))
    (hforest : ∀ A, y A ≠ 0 → (R.filter (fun e => e.1 ∈ A ∧ e.2 ∈ A)).card + 1 ≤ A.card) :
    (∀ u, ρ z u = ∑ A, if u ∈ A then y A else 0) ∧
    (∀ u v, (ρ z u + ρ z v - ρ u v) / 2 = ∑ A, if u ∈ A ∧ v ∈ A then y A else 0) ∧
    (∀ u v, 0 ≤ (ρ z u + ρ z v - ρ u v) / 2 ∧ (ρ z u + ρ z v - ρ u v) / 2 ≤ ρ z u ∧
      (ρ z u + ρ z v - ρ u v) / 2 ≤ ρ z v) ∧
    ∑ A, y A ≤ ∑ u ∈ Finset.univ.erase z, ρ z u - ∑ e ∈ R, (ρ z e.1 + ρ z e.2 - ρ e.1 e.2) / 2 := by sorry

end MetricTSPSublinear

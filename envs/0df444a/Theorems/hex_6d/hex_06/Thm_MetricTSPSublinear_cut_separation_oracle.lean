-- Prove2me | Theorems.hex_6d.hex_06.Thm_MetricTSPSublinear_cut_separation_oracle
-- name    : MetricTSPSublinear.cut_separation_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:31:49.083484+00:00
-- url     : https://prove2.me/theorems/6d068b8f-cbfa-5537-ac8d-2de4c0b0b515
-- title:
--   Sec 9.4: Cut-LP feasibility $\iff$ all $s_0$–$t$ min cuts $\ge 1$ (separation oracle)
-- statement:
--   The min-cut separation oracle for the Cut LP, used in Section 9.4 (Subquadratic Time) of Azarmehr–Behnezhad: "Computing $K_P$ reduces to solving an instance of the Cut LP. Using a minimum-cut algorithm as a separation oracle, we can obtain an algorithm whose runtime is polynomial in $\tilde O(n^{a})$."
--
--   **Setting.** $S$ is a finite set of terminals and $s_0\in S$ is fixed. A point $x$ of the Cut LP on $S$ assigns a value $x_e$ to each unordered pair. It is feasible if $x\ge0$ and
--   $$x(\delta_S(A))=\sum_{e\in\delta_S(A)}x_e\ge1\qquad\text{for every }\emptyset\ne A\subsetneq S,$$
--   where $\delta_S(A)$ is the set of pairs $\{u,v\}$ with $u\in A$ and $v\in S\setminus A$.
--
--   **Claim.** $x$ is feasible if and only if $x\ge0$ and, for every $t\in S\setminus\{s_0\}$,
--   $$x(\delta_S(A))\ge1\qquad\text{for every }A\subseteq S\text{ with }s_0\in A,\ t\notin A .$$
--
--   In words, the exponentially many cut constraints are exactly the $|S|-1$ conditions "the minimum $s_0$–$t$ cut has capacity at least $1$". So $|S|-1$ minimum-cut computations decide feasibility and, when a condition fails, return a violated constraint. This is the separation oracle that makes the Cut LP solvable in polynomial time by the ellipsoid method.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.4 (Subquadratic Time), 'Using a minimum-cut algorithm as a separation oracle' for the Cut LP computing K_P (p.42); Cut LP (P) of Section 2.1 (p.2)

import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cut_separation_oracle {n : ℕ} (S : Finset (Fin n)) (s₀ : Fin n) (hs₀ : s₀ ∈ S)
    (x : Sym2 (Fin n) → ℝ) :
    IsCutFeasible S x ↔
      (∀ e, 0 ≤ x e) ∧ ∀ t ∈ S, t ≠ s₀ → ∀ A ⊆ S, s₀ ∈ A → t ∉ A →
        1 ≤ ∑ e ∈ cutEdges S A, x e := by sorry

end MetricTSPSublinear

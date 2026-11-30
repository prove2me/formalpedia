-- Prove2me | Theorems.hex_cc.hex_df.Thm_RobustOpt2009_RobustMDP_RobustDP_robustValue_convexHull
-- name    : RobustOpt2009.RobustMDP.RobustDP.robustValue_convexHull
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:35:48.837206+00:00
-- url     : https://prove2.me/theorems/ccdf18af-7e7c-5e3a-91ef-32963d3f5e29
-- title:
--   Robust Bellman recursion is invariant under convexification of the uncertainty sets
-- statement:
--   Let $M$ be a finite-horizon robust model with nonempty closed uncertainty sets $P^a_{ti}$ of probability vectors. Let $M'$ be a model with the same stage and terminal costs, whose uncertainty sets are the convex hulls
--   $$P'^a_{ti}=\operatorname{conv}P^a_{ti}.$$
--   Then the robust Bellman recursion (13.3.1) is unchanged, $v'_t=v_t$ for every $t$. For every control $u$, the policy recursion (13.3.4) is also unchanged, $v'^u_t=v^u_t$.
--
--   This is the remark after Theorem 13.3.1: the recursion remains intact when the sets $P^a_{ti}$ are extended to their convex hulls. It is the reason the robust Bellman recursion stays tractable for nonconvex uncertainty sets whose convex hulls have tractable representations. The underlying fact is that a linear function has the same supremum over a set and over its convex hull.
--
--   **Formalization Note** The hypothesis that $M'$ is a model includes closedness of the hulls. This always holds, since the convex hull of a compact subset of $\mathbb R^n$ is compact.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.3.1 (Tractability Issues), remark after Theorem 13.3.1, p. 351. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem robustValue_convexHull {n m N : ℕ} (M M' : Robust.Model n m N)
    (hD : M'.toData = M.toData)
    (hrows : ∀ t i a, M'.rows t i a = convexHull ℝ (M.rows t i a)) :
    (∀ t : ℕ, Robust.robustValue M' t = Robust.robustValue M t) ∧
    (∀ (u : Robust.Control n m N) (t : ℕ), Robust.policyValue M' u t = Robust.policyValue M u t) := by sorry

end RobustOpt2009.RobustMDP.RobustDP

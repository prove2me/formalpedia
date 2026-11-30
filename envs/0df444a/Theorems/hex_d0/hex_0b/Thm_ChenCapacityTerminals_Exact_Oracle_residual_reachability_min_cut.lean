-- Prove2me | Theorems.hex_d0.hex_0b.Thm_ChenCapacityTerminals_Exact_Oracle_residual_reachability_min_cut
-- name    : ChenCapacityTerminals.Exact.Oracle.residual_reachability_min_cut
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:45:06.026128+00:00
-- url     : https://prove2.me/theorems/d00bb0c3-2252-5582-91db-4502aff0ed8b
-- title:
--   A maximum flow yields a minimum $r$-$t$ cut by residual reachability
-- statement:
--   This is the oracle-output step of Section 4.1 of the source on the mission's networks: "A maximum-flow oracle returning a flow yields such a partition by residual reachability. A scalar value alone would not suffice."
--
--   Let $G$ be a directed multigraph on $V$, let $c(u,v)$ be the total capacity from $u$ to $v$, and let $r,t$ be vertices with $t\in V$. Let $g$ be an $r$-to-$t$ flow:
--   1. $0\le g(u,v)\le c(u,v)$ for all $u,v$;
--   2. $g$ conserves flow at every vertex of $V\setminus\{r,t\}$;
--   3. its net inflow at $t$ is $\operatorname{val}$.
--
--   Suppose $g$ is maximum, in the sense that some $r$-$t$ sink side $X$ has $f(X)=\operatorname{val}$. The residual graph of $g$ has a step $u\to w$ (for $u,w\in V$) when
--   $$g(u,w)<c(u,w)\quad\text{or}\quad g(w,u)>0 .$$
--   Let $Z$ be the set of vertices of $V$ not reachable from $r$ by residual steps. Then $Z$ is a minimum $r$-$t$ sink side and
--   $$f(Z)=\operatorname{val}.$$
--
--   So a returned maximum flow determines an explicit minimum cut, which is what the packed oracle calls of Section 4.1 need.
--
--   **Formalization Note.** $c(u,v)$ is `weight G {u} {v}`, residual reachability is `Relation.ReflTransGen` of the residual step relation, and optimality is the mission predicate `OptimalPair`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.1 'Counting full-size oracle calls', second paragraph: 'A maximum-flow oracle returning a flow yields such a partition by residual reachability. A scalar value alone would not suffice.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Oracle

theorem residual_reachability_min_cut (G : Network) (r t : ℕ) (ht : t ∈ G.vertices)
    (g : ℕ → ℕ → ℝ) (val : ℝ)
    (hb : ∀ u v, 0 ≤ g u v ∧ g u v ≤ weight G {u} {v})
    (hc : ∀ v ∈ G.vertices, v ≠ r → v ≠ t →
      (G.vertices.sum fun u => g u v) - (G.vertices.sum fun w => g v w) = 0)
    (hval : (G.vertices.sum fun u => g u t) - (G.vertices.sum fun w => g t w) = val)
    -- g is a maximum flow: its value is attained by some r-to-t cut
    (hmax : ∃ X, PairSide G r t X ∧ cut G X = val) :
    -- the vertices not reachable from r in the residual graph of g form a minimum r-t sink side
    ∃ Z : Finset ℕ,
      (∀ v, v ∈ Z ↔ v ∈ G.vertices ∧ ¬ Relation.ReflTransGen
        (fun u w => u ∈ G.vertices ∧ w ∈ G.vertices ∧
          (g u w < weight G {u} {w} ∨ 0 < g w u)) r v) ∧
      OptimalPair G r t Z ∧ cut G Z = val := by sorry

end ChenCapacityTerminals.Exact.Oracle

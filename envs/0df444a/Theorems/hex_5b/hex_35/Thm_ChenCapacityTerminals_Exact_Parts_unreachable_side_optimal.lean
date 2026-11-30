-- Prove2me | Theorems.hex_5b.hex_35.Thm_ChenCapacityTerminals_Exact_Parts_unreachable_side_optimal
-- name    : ChenCapacityTerminals.Exact.Parts.unreachable_side_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:01:43.42345+00:00
-- url     : https://prove2.me/theorems/5b35a237-fa37-5912-a622-e289eb78b0fe
-- title:
--   Unreachable vertices form a rooted side of cut $0$, hence a rooted minimum cut
-- statement:
--   This is the reachability remark of Section 2 on the mission's networks: "If some vertices are unreachable from $r$ on positive arcs, their set has entering capacity zero. We may therefore assume $r$ reaches all vertices." The schedule's first instruction uses it: "If reachability returns a zero cut, stop."
--
--   Let $G$ be a valid directed network on $V$ with nonnegative capacities and root $r$, and suppose some vertex $v\in V$ is not reachable from $r$ along arcs of positive capacity. Let $Z$ be the set of all vertices of $V$ not reachable from $r$ on positive arcs. Then:
--   1. $Z$ contains $v$ and consists exactly of the unreachable vertices of $V$;
--   2. $f(Z)=0$;
--   3. $Z$ is an optimal rooted sink side: $Z\subseteq V$ is nonempty, $r\notin Z$, and $f(Z)\le f(Y)$ for every rooted side $Y$.
--
--   So the rooted minimum cut is $0$, and it is found by a reachability search.
--
--   **Formalization Note.** Positive reachability is the mission predicate `PositiveReachable`, and optimality is `OptimalRoot`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2, first paragraph ('If some vertices are unreachable from r on positive arcs, their set has entering capacity zero') and Section 4 schedule ('If reachability returns a zero cut, stop').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Parts

theorem unreachable_side_optimal (G : Network) (hV : G.Valid) (r : ℕ) (v : ℕ) (hv : v ∈ G.vertices)
    (hunr : ¬ PositiveReachable G r v) :
    -- the vertices not reachable from r on positive arcs form a rooted sink side of value zero,
    -- which is therefore a rooted minimum cut
    ∃ Z : Finset ℕ, v ∈ Z ∧ (∀ u ∈ Z, ¬ PositiveReachable G r u) ∧
      (∀ u ∈ G.vertices, ¬ PositiveReachable G r u → u ∈ Z) ∧
      cut G Z = 0 ∧ OptimalRoot G r Z := by sorry

end ChenCapacityTerminals.Exact.Parts

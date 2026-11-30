-- Prove2me | Theorems.hex_7c.hex_f2.Thm_ChenCapacityTerminals_Exact_Sched_rooted_min_all_terminals
-- name    : ChenCapacityTerminals.Exact.Sched.rooted_min_all_terminals
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:04:55.156927+00:00
-- url     : https://prove2.me/theorems/7cf2485f-537a-436d-99dd-19fce0c36bd2
-- title:
--   Rooted minimum cut from the cheapest oracle shore over all $r$-$t$ queries
-- statement:
--   This is the exact rooted step behind the final all-terminal batch of the schedule in Section 4 of the source ("If $g=1$, let $J$ consist of all remaining nonroot vertices") and behind the rooted identity $\lambda=\min_{t\ne r}\lambda(r,t)$. It is stated with a lawful exact oracle.
--
--   Let $O$ be a lawful exact oracle, let $G$ be a valid directed network on $V$, and let $r\in V$ with $V\setminus\{r\}\ne\emptyset$. For each nonroot $t$, let $X_t$ be the shore returned by $O$ on the fixed-pair query $(G,r,t)$. Then:
--   1. some nonroot $t$ has the cheapest shore: $f(X_t)\le f(X_s)$ for all nonroots $s$;
--   2. for every such $t$, $X_t$ is a rooted minimum sink side of $G$ and a minimum $r$-$t$ sink side, so
--   $$
--   f(X_t)=\lambda=\min_{s\ne r}\lambda(r,s).
--   $$
--
--   **Formalization Note.** Lawfulness is `LawfulExactOracle`, and optimality is `OptimalRoot` and `OptimalPair`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, schedule step 2 ('If g = 1, let J consist of all remaining nonroot vertices') and proof of Theorem 1.1 (the cheapest reported cut is a rooted optimum).

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Sched

theorem rooted_min_all_terminals (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hV : G.Valid) (r : ℕ) (hr : r ∈ G.vertices) (hn : (G.vertices.erase r).Nonempty) :
    -- a cheapest shore among the r-to-t oracle answers over all nonroots t exists ...
    (∃ t ∈ G.vertices.erase r, ∀ s ∈ G.vertices.erase r,
      cut G (O ⟨G, r, t⟩).shore ≤ cut G (O ⟨G, r, s⟩).shore) ∧
    -- ... and every cheapest shore is a rooted optimum, attaining the minimum of the pair values
    ∀ t ∈ G.vertices.erase r, (∀ s ∈ G.vertices.erase r,
      cut G (O ⟨G, r, t⟩).shore ≤ cut G (O ⟨G, r, s⟩).shore) →
      OptimalRoot G r (O ⟨G, r, t⟩).shore ∧ OptimalPair G r t (O ⟨G, r, t⟩).shore := by sorry

end ChenCapacityTerminals.Exact.Sched

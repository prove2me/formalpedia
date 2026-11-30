-- Prove2me | Theorems.hex_ae.hex_3e.Thm_ChenCapacityTerminals_Exact_Sched_optima_exist_iff
-- name    : ChenCapacityTerminals.Exact.Sched.optima_exist_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:56:57.155778+00:00
-- url     : https://prove2.me/theorems/ae3eabd2-f7b6-5b29-a7cb-5909131edcec
-- title:
--   Rooted, fixed-pair and global minimum cuts exist exactly when a feasible side exists
-- statement:
--   This records when the minima used throughout the source are attained. It covers the rooted value $\lambda=\min_{\emptyset\ne X\subseteq V\setminus\{r\}}f(X)$ (Section 2, "the minimum rooted cut value $\lambda$"), the fixed-pair values $\lambda(r,t)$, and the global minimum cut (Theorem 1.1). The proof of Theorem 1.1 begins: "Fix a good guess $L\le\lambda<2L$ and an optimal rooted sink side $S$."
--
--   Let $G$ be a directed network on a finite vertex set $V$, with arbitrary real capacities, and let $f$ be its cut function. Then:
--   1. a rooted minimum sink side for root $r$ exists if and only if $V\setminus\{r\}\ne\emptyset$;
--   2. a minimum $s$-$t$ sink side exists if and only if $s\ne t$ and $t\in V$;
--   3. a global minimum cut (a minimizer of $f$ over proper nonempty subsets of $V$) exists if and only if $|V|\ge2$.
--
--   In each case the feasible sides form a nonempty finite family, so the minimum of $f$ is attained.
--
--   **Formalization Note.** The optima are the mission predicates `OptimalRoot`, `OptimalPair` and `OptimalGlobal`; no validity hypothesis is needed.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Theorem 1.1 and its proof ('Fix a good guess L <= lambda < 2L and an optimal rooted sink side S'); definitions of the rooted value lambda and pair values lambda(r,t) in Sections 2-3.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Sched

theorem optima_exist_iff (G : Network) (r s t : ℕ) :
    -- a rooted minimum sink side exists iff there is a nonroot vertex
    ((∃ X, OptimalRoot G r X) ↔ (G.vertices.erase r).Nonempty) ∧
    -- a minimum s-t sink side exists iff s ≠ t and t is a vertex
    ((∃ X, OptimalPair G s t X) ↔ s ≠ t ∧ t ∈ G.vertices) ∧
    -- a global minimum cut exists iff there are two distinct vertices
    ((∃ X, OptimalGlobal G X) ↔ 1 < G.vertices.card) := by sorry

end ChenCapacityTerminals.Exact.Sched

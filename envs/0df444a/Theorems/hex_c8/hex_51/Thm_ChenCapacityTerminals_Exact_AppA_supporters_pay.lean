-- Prove2me | Theorems.hex_c8.hex_51.Thm_ChenCapacityTerminals_Exact_AppA_supporters_pay
-- name    : ChenCapacityTerminals.Exact.AppA.supporters_pay
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:46:56.119072+00:00
-- url     : https://prove2.me/theorems/c851659a-56ba-5239-9310-f2af4b2605b4
-- title:
--   Prop. A.1: the $16d$ supporter arcs of capacity $e=\lfloor\lambda/(16d)\rfloor+1$ entering a pair cost $16de>\lambda$
-- statement:
--   This formalizes the padding-pair step of the uniqueness argument in the proof of Proposition A.1 of the source: "A side containing a whole pair and none of its supporters pays $16de>\lambda$." Each padding pair has $16d$ supporters, and "Each supporter sends capacity $e$ to one specified member of its pair", where $e=\lfloor\lambda/(16d)\rfloor+1$.
--
--   Let $G$ be a valid network, meaning every arc has endpoints in the vertex set and nonnegative capacity. Let $X$ be a vertex set and $f(X)$ the total capacity of the arcs entering $X$ from $V\setminus X$. Let $S$ be a family of distinct arc records of $G$ (a sublist of its arc list), each with tail outside $X$ and head in $X$. Then:
--   1. the total capacity of $S$ is at most $f(X)$:
--   $$
--   \sum_{a\in S}c(a)\ \le\ f(X) ;
--   $$
--   2. if moreover $d\ge1$, $S$ has $16d$ arcs, each of capacity $e=\lfloor\lambda/(16d)\rfloor+1$ for a natural number $\lambda$, then
--   $$
--   f(X)\ \ge\ 16de\ >\ \lambda .
--   $$
--
--   In Proposition A.1, $S$ is the set of $16d$ supporter arcs into a padding pair contained in $X$ whose supporters lie outside $X$. Item 2 shows that such a side costs more than the optimum value $\lambda$.
--
--   **Formalization Note.** The cut is the mission's `cut G X`. Distinctness of the records is expressed by `S.Sublist G.arcs`, so parallel arcs are counted with their multiplicity.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix A, proof of Proposition A.1: definition e = floor(lambda/(16d)) + 1 and supporters (p. 13: 'Each supporter sends capacity e to one specified member of its pair'); 'Unique optimum' (p. 13: 'A side containing a whole pair and none of its supporters pays 16de > lambda').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

namespace ChenCapacityTerminals.Exact.AppA

theorem supporters_pay (G : Network) (hG : G.Valid) (X : Finset ℕ) (S : List Arc) (hS : S.Sublist G.arcs)
    (hin : ∀ a ∈ S, a.tail ∈ G.vertices \ X ∧ a.head ∈ X) :
    -- distinct arc records entering X contribute their whole capacity to the cut ...
    (S.map Arc.capacity).sum ≤ cut G X ∧
    -- ... so 16 d supporter arcs of capacity e = ⌊λ/(16d)⌋ + 1 entering a pair cost more than λ
    (∀ d e lam : ℕ, 0 < d → S.length = 16 * d → (∀ a ∈ S, a.capacity = (e : ℝ)) →
      e = lam / (16 * d) + 1 → (lam : ℝ) < cut G X) := by sorry

end ChenCapacityTerminals.Exact.AppA

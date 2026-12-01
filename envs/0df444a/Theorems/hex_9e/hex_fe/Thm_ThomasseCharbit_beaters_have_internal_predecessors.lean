-- Prove2me | Theorems.hex_9e.hex_fe.Thm_ThomasseCharbit_beaters_have_internal_predecessors
-- name    : ThomasseCharbit.beaters_have_internal_predecessors
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-01T06:05:48.676799+00:00
-- url     : https://prove2.me/theorems/9efe8852-63ac-50cd-ac90-4463860bd3c1
-- title:
--   A beater-neighborhood obstruction to minimum indegree one third
-- statement:
--   Let $G$ be a nonempty finite oriented graph with no directed triangle. Suppose $d$ is a nonnegative integer, every vertex has indegree at least $d$, and $|V(G)|\le 3d$. Then some vertex $v$ has outdegree at least $d$, and each vertex $u$ pointing to $v$ has a predecessor $w$ that also points to $v$. In particular the subgraph induced by the vertices pointing to $v$ has minimum indegree at least one. In a counterexample to the strict two-thirds supermajority degree bound, this condition is necessary because the supermajority digraph is triangle-free.
-- source:
--   Thomassé–Charbit research notes, degree-forcing/Beaters.lean, Beaters.forced_beater_set; derivation in degree-forcing/README.md, opening section. The motivating four-order question is in Pierre Charbit, thesis, §5.3, printed p. 70, https://www.irif.fr/~charbit/Recherche/publis/these_en.pdf#page=74. The present statement is the graph lemma from the research notes.

import Mathlib

theorem ThomasseCharbit.beaters_have_internal_predecessors {V : Type*} [Fintype V] [Nonempty V] (arc : V → V → Prop)
    [DecidableRel arc] (d : ℕ) (size : Fintype.card V ≤ 3 * d)
    (opposed : ∀ a b, arc a b → ¬arc b a)
    (noTriangle : ∀ a b c, arc a b → arc b c → ¬arc c a)
    (degree : ∀ v, d ≤ (Finset.univ.filter (fun u => arc u v)).card) :
    ∃ v, d ≤ (Finset.univ.filter (arc v)).card ∧
      ∀ u, arc u v → ∃ w, arc w v ∧ arc w u := by sorry

-- Prove2me | Theorems.hex_6a.hex_83.Thm_IdentifyControl_theorem_4_1
-- name    : IdentifyControl.theorem_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:55:12.808068+00:00
-- url     : https://prove2.me/theorems/6a833864-f5c0-562a-b944-9935135a4e28
-- title:
--   Theorem 4.1 — $S$ identifies unit $s$-$t$-flows iff $(V,E'\setminus S)$ has no undirected cycle
-- statement:
--   Let $G=(V,E)$ be a finite digraph and $s,t\in V$ such that $G$ has an $s$-$t$-path, and let $E'$ be the set of arcs lying on an $s$-$t$-path or on a directed cycle of $G$. Then $S\subseteq E$ is identifying for $X^{\mathrm{flow}}_{G,s,t}$ if and only if $(V,E'\setminus S)$ contains no undirected cycle (loops and pairs of parallel or antiparallel arcs count as undirected cycles).
--
--   Differences from the source:
--   - encoding: a digraph G = (V, E) → finite types V, E with tail and head maps (parallel arcs, antiparallel arcs and loops allowed); paths are simple and identified with their arc sets; reason: the paper's proofs use parallel arcs (Theorem 4.10) and simple paths; same instances
--   - reading: '(V, E′ ∖ S) contains no undirected cycle' → no cycle of the underlying undirected multigraph: distinct arcs and distinct nodes, a loop or two parallel/antiparallel arcs counting as a cycle; reason: the graphic-matroid reading the paper uses ('complements of spanning forests', p. 10); parallel arcs make X^flow non-identified on them
--   - reading: X^flow_{G,s,t}, the s-t-flows of value 1 with balance b_v = −1 at s, 1 at t (s = t not excluded) → the balance vector is b = χ_t − χ_s, which for s = t is 0, so X^flow is then the set of nonnegative circulations; reason: the printed balance formula is contradictory at s = t; this reading keeps the statement true there (the paper's proof applies verbatim) and agrees with the source for every s ≠ t
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Theorem 4.1, pp. 9–10 (PDF 10–11)

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph

set_option autoImplicit false

namespace IdentifyControl

/-- **Theorem 4.1** (Klimm and Matuschke, arXiv:2602.16311v1, Theorem 4.1, pp. 9–10 (PDF 10–11)).
Let `G = (V, E)` be a digraph and `s, t ∈ V` such that there is an `s`-`t`-path in `G`, and let
`E' := {e ∈ E : e is on an s-t-path or directed cycle in G}`. Then `S ⊆ E` is identifying for
`X^flow_{G,s,t}` if and only if `(V, E' ∖ S)` contains no undirected cycle.

**Formalization Note** `V` and `E` are finite types; arcs carry tail and head maps, so parallel
arcs, antiparallel arcs and loops are allowed, and an undirected cycle of the underlying multigraph
may be a loop or a pair of parallel/antiparallel arcs (`Digraph.HasUndirectedCycle`). Paths are
simple. `X^flow` is the set of nonnegative unit `s`-`t`-flows (`Digraph.Xflow`). -/
theorem theorem_4_1 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Digraph V E) (s t : V) (hst : ∃ P : Finset E, G.IsPath s t P) (S : Finset E) :
    IsIdentifying (G.Xflow s t) S ↔
      ¬ G.HasUndirectedCycle (G.arcsOnPathOrCycle s t \ (S : Set E)) := by sorry

end IdentifyControl

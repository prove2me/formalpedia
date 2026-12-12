-- Prove2me | Theorems.hex_61.hex_5c.Thm_WalkingCat_proposition_6
-- name    : WalkingCat.proposition_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T10:08:57.325341+00:00
-- url     : https://prove2.me/theorems/615c2cde-0253-5ebe-a754-beeaa9546eeb
-- title:
--   Proposition 6 — a Tanner graph with all check degrees $\ge 8$ is not biplanar; its bipartite thickness is $\ge 3$ (corrected: $n\ge1$)
-- statement:
--   Let $n\ge1$ and let $G=(D\sqcup C,E)$ be a finite simple bipartite Tanner graph, every edge joining a data vertex in $D$ to a check vertex in $C$, with $|D|=|C|=n$. If every check vertex $c\in C$ has degree
--   $$\deg_G(c)\ge 8,$$
--   then
--
--   1. $G$ is not biplanar: there are no two planar graphs $G_1,G_2$ on $D\sqcup C$ whose edge sets partition $E$; and
--   2. the bipartite thickness of $G$ is at least $3$.
--
--   The result explains why the high-rate check-weight-8 codes of the walking cat architecture (such as Q102 and Q54) cannot be realized in superconducting memory architectures whose syndrome-extraction Tanner graphs are restricted to two planar layers.
--
--   **Formalization Note** Planarity is the published combinatorial notion (rotation systems with zero Euler defect); the bipartite thickness is the least $k$ for which $E$ is partitioned among $k$ planar graphs on $D\sqcup C$.
--
--   Differences from the source:
--   - correction: "Let $n\in\mathbb N$" → $n\ge1$; reason: at $n=0$ the graph is empty, the degree hypothesis holds vacuously, and the empty graph is planar (published `LeanPool.K5MinorFreeChoosability.isPlanar_of_edgeless`), hence biplanar with thickness $0$, so the printed claim fails; the proof's bound $|E_i|\le2|V(G_i)|-4$ needs at least three vertices. With $n\ge1$ the degree hypothesis forces $n\ge8$, so only the empty graph is excluded.
--   - encoding: planar bipartite graph → planar graph given by a rotation system with zero Euler defect, on the same vertex set; reason: combinatorial planarity is equivalent to sphere embeddability for finite graphs, and subgraphs of the bipartite $G$ are bipartite automatically.
--   - encoding: bipartite thickness → the infimum of the $k\in\mathbb N$ for which $E$ is partitioned among $k$ planar graphs on $V(G)$; reason: Lean's infimum of natural numbers; the set is nonempty for finite graphs.
-- source:
--   arXiv:2604.19481v1, Proposition 6 and proof, App. F, p. 108

import Mathlib
import Definitions.hex_76.hex_99.Def_LeanPool_K5MinorFreeChoosability_Planar_Embedding
import Definitions.hex_98.hex_e2.Def_WalkingCat_TannerThickness

namespace WalkingCat

/-- Proposition 6 (arXiv:2604.19481v1, p. 108), with the boundary case `n = 0` excluded: let
`n ≥ 1` and let `G` be a bipartite Tanner graph on `D ⊔ C` with `|D| = |C| = n`. If every check
vertex in `C` has degree at least `8`, then `G` is not biplanar, and the bipartite thickness of
`G` is at least `3`. -/
theorem proposition_6 {D C : Type*} [Fintype D] [Fintype C] (n : ℕ) (hn : 1 ≤ n)
    (hD : Fintype.card D = n) (hC : Fintype.card C = n)
    (G : SimpleGraph (D ⊕ C)) [DecidableRel G.Adj] (hG : IsTannerGraph G)
    (hdeg : ∀ c : C, 8 ≤ G.degree (Sum.inr c)) :
    ¬ IsBiplanar G ∧ 3 ≤ bipartiteThickness G := by sorry

end WalkingCat

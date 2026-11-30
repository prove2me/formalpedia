-- Prove2me | Theorems.hex_bc.hex_30.Thm_InflMaxAdapt_cascade_law_eq
-- name    : InflMaxAdapt.cascade_law_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:11:11.036483+00:00
-- url     : https://prove2.me/theorems/bc30c7f3-2734-528b-88fa-1b3706a81c86
-- title:
--   Arc and edge cascades of a fixed seed set have the same law
-- statement:
--   Let $V$ be a finite set and $p:V\times V\to[0,1]$ symmetric, $p(u,v)=p(v,u)$. In the **arc model** every ordered pair $(x,y)$ is a live arc independently with probability $p(x,y)$, and the cascade $C_{\mathrm{arc}}(S)$ of a seed set $S$ is the set of vertices reachable from $S$ along directed live arcs. In the **edge model** every unordered pair $\{x,y\}$ is a live edge independently with probability $p(x,y)$, and $C_{\mathrm{edge}}(S)$ is the set of vertices joined to $S$ by live edges.
--
--   For every $S\subseteq V$ the two cascades have the same law: for every function $g$ on subsets of $V$,
--   $$\mathbb E_{A}\big[g(C_{\mathrm{arc}}(S))\big]=\mathbb E_{E}\big[g(C_{\mathrm{edge}}(S))\big].$$
--
--   This is the observation behind footnote 3 of the source: although the arc representation reveals the two orientations of a pair independently, the cascade of a fixed seed set only ever inspects arcs leaving already-reached vertices, so its law depends only on $p$ and is the same as in the undirected percolation model.
-- source:
--   de Azevedo–Hennebelle, Adaptivity Gaps for Influence Maximization: Percolation and Depletion (STOC 2027 submission), Section 2, footnote 3 (printed p.5)

import Mathlib
import Definitions.hex_35.hex_24.Def_InflMaxAdapt_arcWeight
import Definitions.hex_d0.hex_4c.Def_InflMaxAdapt_arcCascade
import Definitions.hex_93.hex_3a.Def_InflMaxAdapt_edgeWeight
import Definitions.hex_b8.hex_a9.Def_InflMaxAdapt_edgeCascade
import Definitions.hex_a4.hex_b5.Def_InflMaxAdapt_symmToEdge

namespace InflMaxAdapt

/-- For an undirected instance, the cascade of a fixed seed set has the same law in the arc
representation and in the undirected-edge representation. -/
theorem cascade_law_eq {V : Type} [Fintype V] [DecidableEq V] (p : V → V → ℝ)
    (hp : ∀ u v, 0 ≤ p u v ∧ p u v ≤ 1) (h : IsUndirected p) (S : Finset V) (g : Finset V → ℝ) :
    ∑ A : Finset (V × V), arcWeight p A * g (arcCascade A S) =
      ∑ E : Finset (Sym2 V), edgeWeight (symmToEdge p h) E * g (edgeCascade E S) := by sorry

end InflMaxAdapt

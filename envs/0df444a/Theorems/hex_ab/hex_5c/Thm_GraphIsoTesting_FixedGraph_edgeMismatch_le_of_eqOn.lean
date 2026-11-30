-- Prove2me | Theorems.hex_ab.hex_5c.Thm_GraphIsoTesting_FixedGraph_edgeMismatch_le_of_eqOn
-- name    : GraphIsoTesting.FixedGraph.edgeMismatch_le_of_eqOn
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:36:25.301134+00:00
-- url     : https://prove2.me/theorems/ab5c16b9-b662-53fb-969f-7727b3ce996a
-- title:
--   Changing an alignment on $t$ vertices costs at most $2dt$ mismatches
-- statement:
--   Let $G,H$ be graphs on a common finite vertex set $V$, where $G$ has maximum degree at most $d$. For a permutation $\pi$ of $V$ write $\Delta(\pi)=|\pi(E(G))\,\triangle\,E(H)|$ for the number of edge mismatches. If two permutations $\pi,\mu$ agree outside a set $S\subseteq V$, then
--   $$\Delta(\mu)\le\Delta(\pi)+2d\,|S|.$$
--
--   Indeed only the at most $d|S|$ edges of $G$ incident to $S$ can have different images under $\pi$ and $\mu$. This is the cost estimate used in both repair claims of the distance-preservation argument.
-- source:
--   Amit Dror, A Linear Lower Bound on Testing Graph Isomorphism in the Bounded-Degree Model, STOC 2027 submission #130, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/130.pdf, p. 13, proof of Claim 3.4 ('Changing a bijection on t vertices affects only the images of edges incident to those vertices, of which there are at most dt')

import Mathlib
import Definitions.hex_87.hex_66.Def_GraphIsoTesting_FixedGraph_GraphModel

namespace GraphIsoTesting.FixedGraph

theorem edgeMismatch_le_of_eqOn {V : Type} [Fintype V] (G H : SimpleGraph V) (d : ℕ)
    (hG : DegreeBound G d) (π μ : Equiv.Perm V) (S : Finset V)
    (hS : ∀ v, v ∉ S → μ v = π v) :
    edgeMismatch G H μ ≤ edgeMismatch G H π + 2 * d * S.card := by sorry

end GraphIsoTesting.FixedGraph

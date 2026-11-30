-- Prove2me | Theorems.hex_a3.hex_6b.Thm_NetworkEquilibriumCLS_LinearNash_bilinear_coordination_reduces
-- name    : NetworkEquilibriumCLS.LinearNash.bilinear_coordination_reduces
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:49:18.139854+00:00
-- url     : https://prove2.me/theorems/a36b4965-66fc-48a8-83b5-76d42b554f6f
-- title:
--   Bilinear-KKT reduces to Network-Coordination-Nash
-- statement:
--   Bilinear-KKT reduces in polynomial time to Network-Coordination-Nash:
--
--   $$\textsc{Bilinear-KKT}\ \le_p\ \textsc{Network-Coordination-Nash}.$$
--
--   An instance of Bilinear-KKT is a rational symmetric matrix $Q\in\mathbb Q^{m\times m}$ ($m\ge1$) with zero diagonal and a vector $c\in\mathbb Q^m$; an answer is an exact rational KKT point of $p(z)=\tfrac12 z^\top Qz+c^\top z$ on $[0,1]^m$, i.e. $z_i>0\Rightarrow (Qz+c)_i\le 0$ and $z_i<1\Rightarrow (Qz+c)_i\ge0$. An instance of Network-Coordination-Nash is a binary-action network coordination game with rational edge payoffs in $[0,1]$, and an answer is an exact rational mixed Nash equilibrium $x\in[0,1]^N$.
--
--   The instance map is the $(m+1)$-player construction of Lemma 2.5, and the decoder returns the first $m$ coordinates of the equilibrium; it is correct for every exact equilibrium of the constructed game.
--
--   **Formalization Note** Both maps run in polynomial time on Cook's one-tape machines; the decoder reads the tagged pair `x # y` of the source instance and the target answer.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Lemma 2.5 (p.7) and its proof

import Mathlib
import Definitions.hex_98.hex_93.Def_NetworkEquilibriumCLS_LinearNash_Complexity

namespace NetworkEquilibriumCLS.LinearNash

theorem bilinear_coordination_reduces : SearchReduces bilinearSearch coordinationSearch := by sorry

end NetworkEquilibriumCLS.LinearNash

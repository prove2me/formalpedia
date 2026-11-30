-- Prove2me | Theorems.hex_6f.hex_c3.Thm_SPGT_S9B_claim1
-- name    : SPGT.S9B.claim1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:45:56.657575+00:00
-- url     : https://prove2.me/theorems/6fc3c13a-f029-59d8-9e62-d3365ad8dbb8
-- title:
--   CRST 9.6, claim (1): a resolving vertex with a nonneighbour in a strip
-- statement:
--   Let $G$ be a Berge graph such that neither $G$ nor its complement $\overline G$ contains an appearance of a $K_4$-enlargement or an overshadowed appearance of $K_4$, and let $L$ be a maximal striation in $G$ with strips $S_i=(A_i,C_i,B_i)$ $(1\le i\le m)$ and antistrips $T_j=(X_j,Z_j,Y_j)$ $(1\le j\le n)$. Write $V(L)$ for the union of their vertex sets. For a vertex $f\notin V(L)$ let $N_L(f)$ be its set of neighbours in $V(L)$. As in the proof of 9.6, let $N$ be the set of vertices $f\notin V(L)$ such that $N_L(f)$ resolves $L$, and $M$ the set of the other vertices outside $V(L)$ (by 9.4 their neighbour sets are local with respect to $L$).
--
--   If some $f\in N$ has a nonneighbour in $V(S_1)\cup\dots\cup V(S_m)$, then $G$ admits a balanced skew partition.
--
--   This is claim (1) in the proof of 9.6; together with its complementary form it shows that $N$ is complete to all strips and $M$ is anticomplete to all antistrips.
--
--   **Formalization Note** Strips, antistrips, striations, local and resolving sets are those of the mission's `StrongPerfectGraph.DoubleSplit` definitions; lengths of rungs are numbers of edges, so a rung of length one is a list with two vertices.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006) 51-229, https://annals.math.princeton.edu/2006/164-1/p02 , Section 9, proof of 9.6 (p. 117-118), claim (1)

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph StrongPerfectGraph.DoubleSplit

namespace SPGT.S9B

theorem claim1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G)
    (hEnl : ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (L : Striation V) (hL : IsMaximalStriation G L)
    (f : V) (hf : f ∉ L.verts) (hres : ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f v})
    (s : V) (hs : s ∈ L.allStripVerts) (hfs : ¬ G.Adj f s) :
    AdmitsBalancedSkewPartition G := by sorry

end SPGT.S9B

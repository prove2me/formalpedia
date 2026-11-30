-- Prove2me | Theorems.hex_79.hex_c0.Thm_SPGT_S58_lemma_8_1
-- name    : SPGT.S58.lemma_8_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:31:16.256498+00:00
-- url     : https://prove2.me/theorems/79c0d52b-a3a7-5417-bd34-8c0ddbced4e0
-- title:
--   CRST 8.1: all $uv$-rungs of a strip system have the same parity
-- statement:
--   Let $G$ be a Berge graph, let $J$ be a 3-connected graph, and let $(S,N)$ be a $J$-strip system in $G$: sets $S_{uv}=S_{vu}\subseteq V(G)$ for the edges $uv$ of $J$ and $N_v\subseteq V(G)$ for the vertices $v$ of $J$, satisfying the strip-system axioms (pairwise disjoint strips, $N_u\subseteq\bigcup_v S_{uv}$, every vertex of $S_{uv}$ lies on a $uv$-rung, no edges between strips of disjoint edges, $N_u\cap S_{uv}$ complete to $N_u\cap S_{uw}$ and no other edges between $S_{uv}$ and $S_{uw}$, and special rungs with the cycle-parity property). A $uv$-rung is an induced path $R$ with $V(R)\subseteq S_{uv}$ whose unique vertex in $N_u$ is its first vertex and whose unique vertex in $N_v$ is its last vertex.
--
--   Then for every edge $uv$ of $J$ and any two $uv$-rungs $R_1,R_2$,
--
--   $$|V(R_1)|\equiv |V(R_2)| \pmod 2.$$
--
--   This is the statement that the parity of a rung depends only on its strip; it is what makes every choice of rungs of a strip system a line graph of a *bipartite* subdivision of $J$.
--
--   **Formalization Note** Rungs are lists of vertices, so lengths are vertex counts (the paper's length plus one); the parity statement is unaffected.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), Section 8, statement 8.1, p. 99

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem lemma_8_1 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hS : IsStripSystem J G S N)
    (u v : W) (huv : J.Adj u v) (R₁ R₂ : List V) (h₁ : IsRung G S N u v R₁) (h₂ : IsRung G S N u v R₂) :
    R₁.length % 2 = R₂.length % 2 := by sorry

end SPGT.S58

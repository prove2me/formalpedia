-- Prove2me | Theorems.hex_97.hex_83.Thm_SPGT_S58_choice_is_appearance
-- name    : SPGT.S58.choice_is_appearance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:29:36.138059+00:00
-- url     : https://prove2.me/theorems/9783bd40-9ddd-59b6-900e-cf39b6823a49
-- title:
--   A choice of rungs of a strip system forms an appearance (CRST 8.1)
-- statement:
--   Let $G$ be a Berge graph, let $J$ be a 3-connected graph, and let $(S,N)$ be a $J$-strip system in $G$. Suppose that for every edge $uv$ of $J$ we choose a $uv$-rung $R_{uv}$ (an induced path of $G$ inside the strip $S_{uv}$ whose unique vertex in $N_u$ is its first vertex and whose unique vertex in $N_v$ is its last vertex), with $R_{vu}$ the reverse of $R_{uv}$. Then the rungs $(R_{uv})$ form an appearance of $J$ in $G$: the subgraph of $G$ induced on their union is the line graph $L(H)$ of a bipartite subdivision $H$ of $J$, the rung $R_{uv}$ being the line graph of the branch of $H$ between $u$ and $v$.
--
--   The key ingredient is CRST 8.1: for each edge $uv$ of $J$, all $uv$-rungs have lengths of the same parity (a cycle of $J$ of length at least four through $uv$, completed by rungs, gives a hole of $G$, which must be even). Together with the parity axiom of strip systems this makes $H$ bipartite. This statement is used throughout CRST Section 8 ("this choice of rungs forms $L(H)$").
--
--   **Formalization Note** An appearance is encoded by its rung lists; bipartiteness of $H$ is the existence of $\mathrm{col}:V(J)\to\mathbb Z/2$ with $\mathrm{col}(u)+\mathrm{col}(v)\equiv |R_{uv}|$ (number of vertices of the rung).
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, Section 8, p. 99, statement 8.1 and the paragraph following it

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem choice_is_appearance {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hS : IsStripSystem J G S N)
    (R : W → W → List V) (hR : IsChoiceOfRungs J G S N R) : IsAppearance J G R := by sorry

end SPGT.S58

-- Prove2me | Theorems.hex_56.hex_e6.Thm_SPGT_S58_lemma_8_4
-- name    : SPGT.S58.lemma_8_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:29:37.860855+00:00
-- url     : https://prove2.me/theorems/56e64cbb-9558-55be-bf4b-b197ed104eed
-- title:
--   CRST 8.4: saturation transfers from one choice of rungs to the strip system
-- statement:
--   Let $G$ be a Berge graph and $J$ a 3-connected graph, and let $(S,N)$ be a $J$-strip system in $G$, nondegenerate if $J=K_4$. Let $y\in V(G)\setminus V(S,N)$ and let $X$ be the set of neighbours of $y$. Suppose there is a choice of rungs forming a line graph $L(H)$ that is saturated by $X$ (for every branch vertex $u$ of $H$, at most one edge of $H$ at $u$ is not in $X$). Then at least one of the following holds:
--
--   1. $X$ saturates the strip system: for every vertex $u$ of $J$ there is at most one neighbour $v$ of $u$ with $N_u\cap S_{uv}\not\subseteq X$;
--   2. some $J$-enlargement has a nondegenerate appearance in $G$;
--   3. $J=K_4$ and some appearance of $J$ in $G$ is overshadowed.
--
--   This is the step in the proof of CRST 5.4 (= 8.6) that passes from "$y$ is major with respect to one line graph" to "$y$ is major with respect to the maximal strip system"; it is used in claim (1) of 8.5.
--
--   **Formalization Note** The choice of rungs is a list-valued function $R$; the saturation hypothesis is stated for the strip system $(S_{uv}=V(R_{uv}),\ N_u=\delta_H(u))$ of the line graph it forms.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, Section 8, pp. 100-101, statement 8.4

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem lemma_8_4 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hS : IsStripSystem J G S N)
    (hnd : IsK4Graph J → IsNondegenerateSS J G S N) (y : V) (hy : y ∉ ssVerts J S)
    (R : W → W → List V) (hR : IsChoiceOfRungs J G S N R)
    (hsat : Saturates J (appS R) (appN J R) {x | G.Adj y x}) :
    Saturates J S N {x | G.Adj y x} ∨ EnlargementAppearsNondeg J G ∨
      (IsK4Graph J ∧ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R') := by sorry

end SPGT.S58

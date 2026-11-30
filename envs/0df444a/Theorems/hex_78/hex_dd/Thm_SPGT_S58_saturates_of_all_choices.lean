-- Prove2me | Theorems.hex_78.hex_dd.Thm_SPGT_S58_saturates_of_all_choices
-- name    : SPGT.S58.saturates_of_all_choices
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:47:52.175236+00:00
-- url     : https://prove2.me/theorems/78dd6c6d-5317-5e5d-9e4d-1de305308c6b
-- title:
--   Saturating every choice of rungs saturates the strip system
-- statement:
--   Let $(S,N)$ be a $J$-strip system in a graph $G$ and let $X\subseteq V(G)$. Suppose that for every choice of rungs $(R_{uv})$, forming $L(H)$, the set $X$ saturates $L(H)$: for every vertex $u$ of $J$ at most one edge of $H$ at $u$ (that is, at most one first vertex of a rung $R_{uv}$) lies outside $X$. Then $X$ saturates the strip system: for every vertex $u$ of $J$ there is at most one neighbour $v$ of $u$ such that
--   $$N_u\cap S_{uv}\not\subseteq X.$$
--
--   This is the first step of the proof of CRST 8.4: a violation at $u$ for the strip system can be realized by rungs through the two offending vertices of $N_u$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, Section 8, p. 100, proof of 8.4, first paragraph ("If every choice of rungs is saturated, then X saturates the strip system")

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem saturates_of_all_choices {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W)
    (S : W → W → Set V) (N : W → Set V) (hS : IsStripSystem J G S N) (X : Set V)
    (hall : ∀ R, IsChoiceOfRungs J G S N R → Saturates J (appS R) (appN J R) X) :
    Saturates J S N X := by sorry

end SPGT.S58

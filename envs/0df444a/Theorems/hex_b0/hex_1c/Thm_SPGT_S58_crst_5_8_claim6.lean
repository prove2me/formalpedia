-- Prove2me | Theorems.hex_b0.hex_1c.Thm_SPGT_S58_crst_5_8_claim6
-- name    : SPGT.S58.crst_5_8_claim6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:02:50.851156+00:00
-- url     : https://prove2.me/theorems/b01c3c19-8908-5a6c-bf03-8a6edd650ddb
-- title:
--   CRST 5.8 claim (6): $X_1\subseteq N_u$, $X_2\subseteq V(R_{v_1v_2})$
-- statement:
--   Let $G$ be a Berge graph, $J$ a 3-connected graph and $L(H)$ an appearance of $J$ in $G$ ($H$ a bipartite subdivision of $J$, $L(H)$ an induced subgraph of $G$). For a vertex $v$ of $J$ let $N_v=\delta_H(v)$, and for an edge $uv$ of $J$ let $R_{uv}$ be the path of $L(H)$ formed by the edges of the branch of $H$ between $u$ and $v$. Let $P$ be an induced path $p_1\text{-}\cdots\text{-}p_n$ of $G$ with $n\ge 2$ and $V(P)\cap V(L(H))=\emptyset$, no vertex of which is major with respect to $L(H)$, such that the set $X$ of attachments of $V(P)$ in $L(H)$ is not local. Let $X_1$ be the set of attachments of $\{p_1,\dots,p_{n-1}\}$ and $X_2$ that of $\{p_2,\dots,p_n\}$ in $L(H)$. Suppose there are a vertex $u$ and an edge $v_1v_2$ of $J$ with $X_1\subseteq N_u$ and $X_2\subseteq V(R_{v_1v_2})$. Then the conclusion of 5.8 holds for $P$: statement 1 or one of 2(a)–2(d) of CRST 5.8 (with $p_1,p_2$ there being the two ends $p_1,p_n$ of $P$).
--
--   This is one of the cases (2)–(7) in the proof of CRST 5.8, where $P$ arises as a minimal connected set $F$ whose attachments are not local.
--
--   **Formalization Note.** The appearance is encoded by its rungs (`IsAppearance`); the outcome is the definition `Outcome58` of `SPGT_S58d`; $X_1, X_2$ are `attachments` of the vertex sets of `P.dropLast` and `P.tail`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, pp. 84-85, proof of 5.8, statement (6)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_83.hex_74.Def_SPGT_S58d
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem crst_5_8_claim6 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (P : List V)
    (hP : IsInducedPath G P) (hP2 : 2 ≤ P.length) (hPd : ∀ z ∈ P, z ∉ appVerts J R)
    (hnm : ∀ z ∈ P, ¬ IsMajor J G (appS R) (appN J R) z)
    (hnl : ¬ IsLocal J (appS R) (appN J R) (attachments G {z | z ∈ P} (appVerts J R)))
    (u v₁ v₂ : W) (hadj : J.Adj v₁ v₂) (h₁ : attachments G {z | z ∈ P.dropLast} (appVerts J R) ⊆ appN J R u)
    (h₂ : attachments G {z | z ∈ P.tail} (appVerts J R) ⊆ appS R v₁ v₂) :
    Outcome58 J G R P := by sorry

end SPGT.S58

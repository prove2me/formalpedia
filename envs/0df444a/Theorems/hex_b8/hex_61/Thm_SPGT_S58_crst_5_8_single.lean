-- Prove2me | Theorems.hex_b8.hex_61.Thm_SPGT_S58_crst_5_8_single
-- name    : SPGT.S58.crst_5_8_single
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:02:51.493135+00:00
-- url     : https://prove2.me/theorems/b8610ed3-b99b-5c93-8f10-9b423b4606fd
-- title:
--   CRST 5.8 for a single non-major vertex
-- statement:
--   Let $G$ be Berge, $J$ 3-connected and $L(H)$ an appearance of $J$ in $G$. Let $y\in V(G)\setminus V(L(H))$ be a vertex that is not major with respect to $L(H)$ and whose set of neighbours in $L(H)$ is not local. Then the conclusion of 5.8 holds for the one-vertex path $P=y$ (so $p_1=p_2=y$).
--
--   This is the case $|F|=1$ at the start of the proof of 5.8, deduced there from 5.7.4–5.7.6.
--
--   **Formalization Note.** The appearance is encoded by its rungs (`IsAppearance`); the outcome is the definition `Outcome58` of `SPGT_S58d`; $X_1, X_2$ are `attachments` of the vertex sets of `P.dropLast` and `P.tail`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 82, proof of 5.8, first paragraph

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

theorem crst_5_8_single {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (J : SimpleGraph W) (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R)
    (y : V) (hy : y ∉ appVerts J R)
    (hnl : ¬ IsLocal J (appS R) (appN J R) (attachments G {y} (appVerts J R)))
    (hnm : ¬ IsMajor J G (appS R) (appN J R) y) :
    Outcome58 J G R [y] := by sorry

end SPGT.S58

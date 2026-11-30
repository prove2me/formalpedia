-- Prove2me | Theorems.hex_93.hex_29.Thm_SPGT_S9B_rungs_or_antirungs_short
-- name    : SPGT.S9B.rungs_or_antirungs_short
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:45:54.554319+00:00
-- url     : https://prove2.me/theorems/93290043-f9af-536b-8cb8-468e2f782f1e
-- title:
--   Rungs or antirungs of a striation in a Berge graph have length one
-- statement:
--   Let $G$ be a Berge graph and $L$ a striation in $G$ with strips $S_i=(A_i,C_i,B_i)$ and antistrips $T_j=(X_j,Z_j,Y_j)$. Then either every rung of every strip has length one, or every antirung of every antistrip has length one:
--
--   $$\bigl(\forall i,\ \forall\ S_i\text{-rung } P:\ |E(P)|=1\bigr)\ \lor\ \bigl(\forall j,\ \forall\ T_j\text{-antirung } Q:\ |E(Q)|=1\bigr).$$
--
--   This is the consequence of 9.1 used repeatedly in the proof of 9.6 ("by 9.1 we may assume that all antirungs have length 1", "$z\in Z_1$ is complete to $V(S_1)$ by 9.1"): a rung and an antirung of length greater than one would lie in a common knot formed from a twist of the striation, contradicting 9.1.
--
--   **Formalization Note** Strips, antistrips, striations, local and resolving sets are those of the mission's `StrongPerfectGraph.DoubleSplit` definitions; lengths of rungs are numbers of edges, so a rung of length one is a list with two vertices.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006) 51-229, https://annals.math.princeton.edu/2006/164-1/p02 , Section 9, proof of 9.6 (p. 117-118), uses of 9.1 in claim (3) and the last paragraph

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

theorem rungs_or_antirungs_short {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (L : Striation V) (hL : IsStriation G L) :
    (∀ (i : Fin L.m) (p : List V), IsRung G (L.A i) (L.C i) (L.B i) p → p.length = 2) ∨
    (∀ (j : Fin L.n) (q : List V), IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q → q.length = 2) := by sorry

end SPGT.S9B

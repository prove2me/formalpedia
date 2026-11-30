-- Prove2me | Theorems.hex_88.hex_b8.Thm_SPGT_minimum_imperfect_dominant_pair
-- name    : SPGT.minimum_imperfect_dominant_pair
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:38:01.212245+00:00
-- url     : https://prove2.me/theorems/88b8f72a-5ca8-592e-b1b2-1df917c32f8f
-- title:
--   Adding the edge of a dominant pair to a minimum imperfect graph
-- statement:
--   Let $G$ be a minimum imperfect graph and let $(x,y)$ be a dominant pair of $G$ (distinct nonadjacent vertices such that every other vertex is adjacent to $x$ or $y$). Let $G'$ be obtained from $G$ by adding the edge $xy$. Then $G'$ is Berge and $G'$ is not perfect.
--
--   This is claims (1) and (2) in the proof of 1.1 in Chudnovsky–Seymour; together with the choice of a minimum counterexample with the maximum number of edges it disposes of the dominant-pair outcome.
--
--   **Formalization Note.** Graphs are `SimpleGraph V` on a finite type; the vocabulary (M-join, prisms, double diamond, odd wheel, appearances of $K_4$, classes $F_1,\dots,F_7$) is the definition file `SPGT_Core`; Berge, perfect, basic, proper 2-join and balanced skew partition are the mission's `StrongPerfectGraph.Main` definitions.
-- source:
--   Chudnovsky, Seymour, Even pairs in Berge graphs, J. Combin. Theory Ser. B 99 (2009) 370-377, https://web.math.princeton.edu/~pds/papers/evenpairs/paper.pdf, proof of 1.1, claims (1) and (2)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect

open StrongPerfectGraph.Main

namespace SPGT

theorem minimum_imperfect_dominant_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsMinimumImperfect G) (x y : V) (hxy : IsDominantPair G x y) :
    IsBerge (G ⊔ SimpleGraph.edge x y) ∧ ¬ IsPerfect (G ⊔ SimpleGraph.edge x y) := by sorry

end SPGT

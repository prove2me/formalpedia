-- Prove2me | Theorems.hex_a8.hex_67.Thm_SPGT_impoverished_decomposition
-- name    : SPGT.impoverished_decomposition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:38:03.265816+00:00
-- url     : https://prove2.me/theorems/a867d9e2-6b7b-59ac-9a97-d1d7e4ae3f0d
-- title:
--   Even pairs in impoverished Berge graphs
-- statement:
--   Let $G$ be a graph such that both $G$ and $\overline G$ belong to the class $F_7$ of CRST (in particular $G$ is Berge, and neither $G$ nor $\overline G$ contains an odd wheel, a long prism or a double diamond, so $G$ is *impoverished* in the sense of Chudnovsky–Seymour). Then either
--
--   1. $G$ admits a star cutset, or
--   2. $G$ has an even pair, or
--   3. $G$ has a dominant pair, or
--   4. $G$ is a complete graph.
--
--   This is Theorem 1.3 of Chudnovsky–Seymour, which replaces the final 55 pages of the original proof of the strong perfect graph theorem.
--
--   **Formalization Note.** Graphs are `SimpleGraph V` on a finite type; the vocabulary (M-join, prisms, double diamond, odd wheel, appearances of $K_4$, classes $F_1,\dots,F_7$) is the definition file `SPGT_Core`; Berge, perfect, basic, proper 2-join and balanced skew partition are the mission's `StrongPerfectGraph.Main` definitions.
-- source:
--   Chudnovsky, Seymour, Even pairs in Berge graphs, J. Combin. Theory Ser. B 99 (2009) 370-377, https://web.math.princeton.edu/~pds/papers/evenpairs/paper.pdf, Theorem 1.3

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

theorem impoverished_decomposition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h1 : F7 G) (h2 : F7 Gᶜ) :
    AdmitsStarCutset G ∨ (∃ x y, IsEvenPair G x y) ∨ (∃ x y, IsDominantPair G x y) ∨
      G = ⊤ := by sorry

end SPGT

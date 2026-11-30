-- Prove2me | Theorems.hex_a4.hex_fe.Thm_SPGT_Tools_lemma_2_4
-- name    : SPGT.Tools.lemma_2_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:32.523625+00:00
-- url     : https://prove2.me/theorems/a4fef1e4-b9fc-52e2-bd27-5da252dc4059
-- title:
--   CRST 2.4: linking a vertex onto a triangle
-- statement:
--   Let $G$ be Berge and let $\{a_1,a_2,a_3\}$ be a triangle. Suppose a vertex $v$ can be linked onto the triangle via paths $P_1,P_2,P_3$: the paths are pairwise vertex-disjoint, $a_i$ is the first vertex of $P_i$, for $i\ne j$ the only edge between $V(P_i)$ and $V(P_j)$ is $a_ia_j$, and $v$ has a neighbour in each $P_i$. Then $v$ is adjacent to at least two of $a_1,a_2,a_3$.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 61, 2.4

import Mathlib
import Definitions.hex_93.hex_0e.Def_SPGT_ToolsDefs
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair

open StrongPerfectGraph.Main

namespace SPGT.Tools

theorem lemma_2_4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (v : V) (a : Fin 3 → V)
    (P : Fin 3 → List V) (hP : ∀ i, IsInducedPath G (P i)) (ha : ∀ i, (P i).head? = some (a i))
    (hdisj : ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j)
    (hedge : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, (G.Adj x y ↔ x = a i ∧ y = a j))
    (hv : ∀ i, ∃ x ∈ P i, G.Adj v x) :
    ∃ i j, i ≠ j ∧ G.Adj v (a i) ∧ G.Adj v (a j) := by sorry

end SPGT.Tools

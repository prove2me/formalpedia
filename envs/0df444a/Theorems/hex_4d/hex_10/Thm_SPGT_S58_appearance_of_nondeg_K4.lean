-- Prove2me | Theorems.hex_4d.hex_10.Thm_SPGT_S58_appearance_of_nondeg_K4
-- name    : SPGT.S58.appearance_of_nondeg_K4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:51:38.845133+00:00
-- url     : https://prove2.me/theorems/4d10ac97-8bfd-40e0-9a48-c3ce288d380e
-- title:
--   A nondegenerate appearance of $K_4$ as a rung system
-- statement:
--   Let $G$ be a graph and suppose that $K_4$ has a nondegenerate appearance in $G$: there is a bipartite subdivision $H$ of $K_4$ such that $L(H)$ is an induced subgraph of $G$ and no 4-cycle of $H$ contains all four branch vertices. Then this appearance can be described by rungs inside $G$: there are induced paths $R_{uv}$ ($uv\in E(K_4)$) of $G$ forming an appearance of $K_4$ in $G$ (in the sense of the definition `SPGT_LineGraph`) which is nondegenerate, i.e. there is no cycle $a\text{-}b\text{-}c\text{-}d$ of $K_4$ whose four branches all have length one.
--
--   This translates the hypothesis of CRST 5.1 into the language used in §§5–8.
--
--   **Formalization Note** Appearances are encoded by rung lists (see the definition `SPGT_LineGraph`): `R u v` is the induced path of $G$ formed by the edges of the branch $B_{uv}$ of $H$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, pp. 72 and 75 (definitions of appearance and degenerate appearance), hypothesis of 5.1

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem appearance_of_nondeg_K4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : AppearsK4Nondegenerate G) :
    ∃ R : Fin 4 → Fin 4 → List V, IsAppearance (⊤ : SimpleGraph (Fin 4)) G R ∧
      ¬ IsDegenerateApp (⊤ : SimpleGraph (Fin 4)) R := by sorry

end SPGT.S58

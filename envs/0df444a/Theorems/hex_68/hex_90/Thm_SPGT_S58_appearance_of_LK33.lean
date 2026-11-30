-- Prove2me | Theorems.hex_68.hex_90.Thm_SPGT_S58_appearance_of_LK33
-- name    : SPGT.S58.appearance_of_LK33
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:51:46.690038+00:00
-- url     : https://prove2.me/theorems/6890ea5f-92fe-5ace-bd9a-f58b52830202
-- title:
--   An induced $L(K_{3,3})$ as an appearance of $K_{3,3}$
-- statement:
--   Let $G$ be a graph containing $L(K_{3,3})$ as an induced subgraph. Then $K_{3,3}$ has an appearance $L(H_0)$ in $G$ with $H_0=K_{3,3}$: there is a rung system $R$ forming an appearance of $K_{3,3}$ in $G$ in which every branch has length one.
--
--   This translates the hypothesis of CRST 5.2 into the language used in §§5–8.
--
--   **Formalization Note** Appearances are encoded by rung lists (see the definition `SPGT_LineGraph`): `R u v` is the induced path of $G$ formed by the edges of the branch $B_{uv}$ of $H$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, p. 76, proof of 5.2 assuming 5.4

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem appearance_of_LK33 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : ContainsLK33 G) :
    ∃ R : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → List V, IsAppearance K33 G R ∧ IsK33App K33 R := by sorry

end SPGT.S58

-- Prove2me | Theorems.hex_a1.hex_66.Thm_SPGT_S58_appearance_strip
-- name    : SPGT.S58.appearance_strip
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:51:36.297601+00:00
-- url     : https://prove2.me/theorems/a166247c-2458-5dfc-8264-697059079a1c
-- title:
--   An appearance is a strip system
-- statement:
--   Let $L(H)$ be an appearance of a graph $J$ in a graph $G$, with rungs $R_{uv}$ ($uv\in E(J)$). Setting $S_{uv}=V(R_{uv})$ and $N_v=\delta_H(v)$ (the first vertices of the rungs at $v$) defines a $J$-strip system $(S,N)$ in $G$, and the rungs $R_{uv}$ form a choice of rungs for it.
--
--   This is the remark 'regard $L(H_0)$ as a $J$-strip system in the natural way' in the proof of CRST 8.6.
--
--   **Formalization Note** Appearances are encoded by rung lists (see the definition `SPGT_LineGraph`): `R u v` is the induced path of $G$ formed by the edges of the branch $B_{uv}$ of $H$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, p. 105, proof of 8.6 (strip systems defined on p. 98)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem appearance_strip {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (J : SimpleGraph W) (G : SimpleGraph V)
    (R : W → W → List V) (hR : IsAppearance J G R) :
    IsStripSystem J G (fun u v => appS R u v) (appN J R) ∧
      IsChoiceOfRungs J G (fun u v => appS R u v) (appN J R) R := by sorry

end SPGT.S58

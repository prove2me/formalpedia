-- Prove2me | Theorems.hex_97.hex_cb.Thm_SPGT_S61_claim1c
-- name    : SPGT.S61.claim1c
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:35:30.253667+00:00
-- url     : https://prove2.me/theorems/97cb8f74-68b6-5d16-8141-579cf90a79cc
-- title:
--   CRST 6.1, claim (1): four-cycle configuration (outcomes 4-5)
-- statement:
--   Throughout, $L(H)$ is an appearance in the Berge graph $G$ of a 3-connected graph $J$, $Y=V(Q)$ for an antipath $Q$ with ends $y_1,y_2$ and $|Y|\ge2$, every vertex of $Y$ is major, the set $X$ of $Y$-complete vertices does not saturate $L(H)$, and the $(Y\setminus\{y_i\})$-complete vertices saturate $L(H)$ ($i=1,2$). Suppose $J=K_4$, the four branch-vertices of $H$ form a 4-cycle $C$ of $H$, and $X$ consists of at most three edges of $C$. Then either $|V(H)|=6$, or $L(H)$ is degenerate and there are nonadjacent $y,y'\in Y$ such that, with the 4-cycle $a$-$b$-$c$-$d$ and third edges $p,q,r,s$ as in 6.1, the neighbours of $y$ in $L(H)$ are $a,b,d,q,r$ and possibly $c$, and those of $y'$ are $b,c,d,p,s$ and possibly $a$.
--
--   This is the first claim of the proof of 6.1; it does not depend on the parity of $Q$.
--
--   **Formalization Note.** Hypotheses are the predicates `Setting` and `Config1` of definition `SPGT_S61`; the conclusion is `Out45` of `SPGT_S61c`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 86-87, proof of 6.1, claim (1)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_a4.hex_19.Def_SPGT_S61
import Definitions.hex_96.hex_c8.Def_SPGT_S61c
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath

open StrongPerfectGraph.Main SPGT SPGT.S61

namespace SPGT.S61

theorem claim1c {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W)
    (R : W → W → List V) (Q : List V) (hS : Setting G J R Q)
    (hC : Config1 G J R Q) : Out45 G J R {y | y ∈ Q} := by sorry

end SPGT.S61

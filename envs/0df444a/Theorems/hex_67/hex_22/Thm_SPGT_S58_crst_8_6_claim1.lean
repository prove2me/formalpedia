-- Prove2me | Theorems.hex_67.hex_22.Thm_SPGT_S58_crst_8_6_claim1
-- name    : SPGT.S58.crst_8_6_claim1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:41:17.657903+00:00
-- url     : https://prove2.me/theorems/6722af1c-2d58-5389-a67e-2b294f6249af
-- title:
--   CRST 8.6, claim (1): a major vertex gives a balanced skew partition
-- statement:
--   This is claim (1) in the proof of CRST 8.6 (= 5.4), in the corrected form used here.
--
--   Let $G$ be a Berge graph and $J$ a 3-connected graph such that no $J$-enlargement has a nondegenerate appearance in $G$. Let $(S,N)$ be a maximal $J$-strip system in $G$ and let $R=(R_{uv})$ be a choice of rungs of $(S,N)$, forming an appearance $L(H_0)$ of $J$. Assume
--
--   1. if $L(H_0)$ is degenerate, then $H_0=J=K_{3,3}$ (every branch has length one), no $J$-enlargement appears in $G$, and $K_4$ has no nondegenerate appearance in the complement $\overline G$;
--   2. no appearance of $J$ in $G$ is overshadowed.
--
--   If some vertex $y\notin V(S,N)$ is *major* with respect to $(S,N)$ (its neighbours in $V(S,N)$ saturate the strip system), then
--
--   $$G \text{ admits a balanced skew partition.}$$
--
--   In the proof of 8.6 this disposes of the major vertices, so that afterwards every vertex outside the strips lies in a component attaching locally.
--
--   **Formalization Note** Hypothesis 1 includes the extra condition on $\overline G$; without it the paper's 6.1 (hence 8.6) fails on an 11-vertex example (see the mission discussion), while the hypothesis is available where 8.6 is applied (proof of 5.2).
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), proof of 8.6, claim (1), pp. 105-106

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem crst_8_6_claim1 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (hnoE : ¬ EnlargementAppearsNondeg J G)
    (S : W → W → Set V) (N : W → Set V) (hmax : IsMaximalSS J G S N)
    (R : W → W → List V) (hR : IsChoiceOfRungs J G S N R)
    (hdeg : IsDegenerateApp J R → IsK33App J R ∧ ¬ EnlargementAppears J G ∧ ¬ AppearsK4Nondegenerate Gᶜ)
    (hno : ¬ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R')
    (y : V) (hy : IsMajor J G S N y) :
    AdmitsBalancedSkewPartition G := by sorry

end SPGT.S58

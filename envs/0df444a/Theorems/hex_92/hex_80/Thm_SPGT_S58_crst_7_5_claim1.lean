-- Prove2me | Theorems.hex_92.hex_80.Thm_SPGT_S58_crst_7_5_claim1
-- name    : SPGT.S58.crst_7_5_claim1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:51:05.457244+00:00
-- url     : https://prove2.me/theorems/928007c7-57a1-5fcc-ada4-153261f7b663
-- title:
--   CRST 7.5, claim (1): $Y$-complete vertices of $N_{c_1}$ and $N_{c_2}$
-- statement:
--   This is claim (1) in the proof of CRST 7.5.
--
--   Let $G$ be a Berge graph, $J$ a 3-connected graph and $L(H)$ an appearance of $J$ in $G$, with rungs $R_{uv}=L(B_{uv})$ and cliques $N_v=\delta_H(v)$. Let $c_1c_2$ be an edge of $J$ whose branch $B_{c_1c_2}$ has odd length $\ge3$, and let $Y$ be an anticonnected set of $B_{c_1c_2}$-dominant vertices (each nonadjacent to at most one vertex of $N_{c_1}$ and at most one vertex of $N_{c_2}$). Then for $i=1,2$,
--
--   $$\bigl|\{x\in N_{c_i} : x \text{ is not } Y\text{-complete}\}\bigr|\le 1 .$$
--
--   This is the first step of the rung-replacement lemma 7.5: almost all of $N_{c_1}\cup N_{c_2}$ lies in the common neighbourhood of $Y$, which later becomes part of the separator of a skew partition.
-- source:
--   Chudnovsky–Robertson–Seymour–Thomas, The strong perfect graph theorem, Ann. Math. 164 (2006), §7, proof of 7.5, claim (1), p. 94

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_3d.hex_0e.Def_SPGT_S58f
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

open StrongPerfectGraph.Main SPGT

namespace SPGT.S58

theorem crst_7_5_claim1 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W) (hJ : IsThreeConn J)
    (R : W → W → List V) (hR : IsAppearance J G R)
    (c₁ c₂ : W) (hc : J.Adj c₁ c₂) (hodd : Odd (R c₁ c₂).length) (h3 : 3 ≤ (R c₁ c₂).length)
    (Y : Set V) (hY : IsConnectedSet Gᶜ Y) (hdom : ∀ y ∈ Y, IsDominant J G R c₁ c₂ y) :
    {x | x ∈ appN J R c₁ ∧ ¬ IsCompleteTo G x Y}.ncard ≤ 1 ∧
      {x | x ∈ appN J R c₂ ∧ ¬ IsCompleteTo G x Y}.ncard ≤ 1 := by sorry

end SPGT.S58

-- Prove2me | Theorems.hex_6e.hex_5f.Thm_SPGT_S58_outcome1_construct
-- name    : SPGT.S58.outcome1_construct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:08:55.69589+00:00
-- url     : https://prove2.me/theorems/6e5f20a4-7820-4ad0-88b1-4fbc6de9b0dc
-- title:
--   Building the enlargement in outcome 5.8.1
-- statement:
--   Let $J$ be a 3-connected graph and $L(H)$ an appearance of $J$ in a graph $G$; for a vertex $c$ of $H$ write $\delta_H(c)$ for the set of edges of $H$ at $c$, viewed as a clique of $L(H)$. Let $P$ be an induced path of $G$ disjoint from $V(L(H))$, with ends $p_1,p_2$ (possibly equal). Suppose there are vertices $c_1,c_2$ of $H$, not in a common branch of $H$, such that $p_i$ is complete to $\delta_H(c_i)$ for $i=1,2$, and there are no other edges between $V(P)$ and $V(L(H))$ (outcome 5.8.1 of CRST 5.8). Assume moreover that $L(H)$ is nondegenerate if $J=K_4$, and that the parity condition holds: for some bipartition $\mathrm{col}$ of $H$ (as in outcome1_parity), $\mathrm{col}(c_1)+\mathrm{col}(c_2)\equiv|V(P)|$.
--
--   Then some $J$-enlargement has a nondegenerate appearance in $G$. Namely, let $J'$ be obtained from $J$ by subdividing the edges of $J$ carrying $c_1$ or $c_2$ (when these are internal vertices of branches) and adding an edge between them. Then $J'$ is 3-connected and properly contains a subdivision of $J$, and $G[V(L(H))\cup V(P)]$ is a nondegenerate appearance of $J'$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, Section 8, p. 102, proof of 8.5 claim (2): "Then there is an appearance L(H') in G of some J-enlargement J', with L(H) an induced subgraph of L(H'). Moreover, if J' = K3,3 then J = K4, and so L(H) is nondegenerate and therefore so is L(H'). Since J' != K4 it follows that L(H') is nondegenerate"

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_83.hex_74.Def_SPGT_S58d
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem outcome1_construct {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R)
    (hnd : IsK4Graph J → ¬ IsDegenerateApp J R)
    (P : List V) (hP : IsInducedPath G P) (hPd : ∀ z ∈ P, z ∉ appVerts J R) (p₁ p₂ : V)
    (h₁ : P.head? = some p₁) (h₂ : P.getLast? = some p₂)
    (c₁ c₂ : W ⊕ (W × W × ℕ)) (hc₁ : IsHVertex J R c₁) (hc₂ : IsHVertex J R c₂)
    (hnb : ¬ (∃ a b, J.Adj a b ∧ HOnBranch c₁ a b ∧ HOnBranch c₂ a b))
    (hd₁ : ∀ x ∈ HDelta J R c₁, G.Adj p₁ x) (hd₂ : ∀ x ∈ HDelta J R c₂, G.Adj p₂ x)
    (hoth : ∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x →
      (z = p₁ ∧ x ∈ HDelta J R c₁) ∨ (z = p₂ ∧ x ∈ HDelta J R c₂)) 
    (hpar : ∃ col : W → ZMod 2, (∀ u v, J.Adj u v → col u + col v = ((R u v).length : ZMod 2)) ∧
      hcol col c₁ + hcol col c₂ = (P.length : ZMod 2)) :
    EnlargementAppearsNondeg J G := by sorry

end SPGT.S58

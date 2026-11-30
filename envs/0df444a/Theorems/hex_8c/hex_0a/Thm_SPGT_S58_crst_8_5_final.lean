-- Prove2me | Theorems.hex_8c.hex_0a.Thm_SPGT_S58_crst_8_5_final
-- name    : SPGT.S58.crst_8_5_final
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:40:19.135143+00:00
-- url     : https://prove2.me/theorems/8c0aff8b-dd1e-55ac-b311-dcb02662522d
-- title:
--   CRST 8.5, claims (4)-(6) and conclusion
-- statement:
--   Let $G$ be a Berge graph, $J$ a 3-connected graph and $(S,N)$ a maximal $J$-strip system in $G$, with $V(S,N)=\bigcup_{uv\in E(J)}S_{uv}$. Assume that no $J$-enlargement has a nondegenerate appearance in $G$, that $(S,N)$ is nondegenerate if $J=K_4$, and that every choice of rungs forms an appearance of $J$, nondegenerate if $J=K_4$. Let $F\subseteq V(G)\setminus V(S,N)$ be connected, such that for every $f\in F$ and every choice of rungs the neighbours of $f$ do not saturate the line graph formed (claim (1) of 8.5), and such that every connected proper subset of $F$ has local attachments in $V(S,N)$ (minimality). Let $X$ be the set of attachments of $F$ in $V(S,N)$ and suppose $X$ is not local (neither contained in some $N_v$ nor in some strip $S_{uv}$). Assume moreover the conclusion of claim (3): there are two disjoint edges $ab$, $cd$ of $J$ with $X\cap S_{ab}\ne\emptyset\ne X\cap S_{cd}$.
--
--   Then we reach a contradiction; that is, these assumptions are never simultaneously satisfied.
--
--   This statement packages the rest of the proof of CRST 8.5. By minimality, $F$ is the vertex set of a path $f_1\cdots f_n$. Claims (4)–(6) then analyse broad choices of rungs and their traversals, and the final paragraph exhibits an odd hole.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, Section 8, pp. 103-105, proof of 8.5, claims (4), (5), (6) and the final paragraph

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem crst_8_5_final {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hmax : IsMaximalSS J G S N)
    (hnoE : ¬ EnlargementAppearsNondeg J G)
    (hK4 : IsK4Graph J → IsNondegenerateSS J G S N)
    (happ : ∀ R, IsChoiceOfRungs J G S N R → IsAppearance J G R ∧ (IsK4Graph J → ¬ IsDegenerateApp J R))
    (F : Set V) (hFc : IsConnectedSet G F) (hFd : ∀ f ∈ F, f ∉ ssVerts J S)
    (hsat : ∀ f ∈ F, ∀ R, IsChoiceOfRungs J G S N R → ¬ Saturates J (appS R) (appN J R) {x | G.Adj f x})
    (hmin : ∀ F' ⊆ F, F' ≠ F → IsConnectedSet G F' → IsLocal J S N (attachments G F' (ssVerts J S)))
    (hX : ¬ IsLocal J S N (attachments G F (ssVerts J S)))
    (h3 : ∃ a b c d, J.Adj a b ∧ J.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
      (∃ x ∈ attachments G F (ssVerts J S), x ∈ S a b) ∧ (∃ x ∈ attachments G F (ssVerts J S), x ∈ S c d)) : False := by sorry

end SPGT.S58

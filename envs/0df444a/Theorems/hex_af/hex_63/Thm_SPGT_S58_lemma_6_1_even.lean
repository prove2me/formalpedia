-- Prove2me | Theorems.hex_af.hex_63.Thm_SPGT_S58_lemma_6_1_even
-- name    : SPGT.S58.lemma_6_1_even
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-29T11:26:32.703498+00:00
-- url     : https://prove2.me/theorems/af63217b-ed26-4780-bf31-6a08c948b965
-- title:
--   CRST 6.1, case of an even antipath (claims (8)–(13))
-- statement:
--   Let $G$ be Berge, $L(H)$ an appearance in $G$ of a 3-connected graph $J$, and $Y$ a set of major vertices (vertices outside $L(H)$ whose neighbours saturate $L(H)$) such that the set $X$ of $Y$-complete vertices does not saturate $L(H)$. Suppose $Y$ is the vertex set of an antipath $Q$ with ends $y_1\ne y_2$ and even length, and that for $i=1,2$ the set of $(Y\setminus\{y_i\})$-complete vertices saturates $L(H)$. Then then one of the outcomes of the corrected 6.1 holds: (1) $J\in\{K_{3,3},K_4\}$ and some appearance of $J$ in $G$ is overshadowed; (2) $J=K_{3,3}$, $L(H)$ is degenerate and a $J$-enlargement appears in $G$ or in $\overline G$; (3) $J\in\{K_{3,3},K_4\}$, $L(H)$ is degenerate and $K_4$ has a nondegenerate appearance in $\overline G$; (4) $J=K_4$ and $|V(L(H))|=8$; (5) $J=K_4$, $L(H)$ is degenerate and there are nonadjacent $y,y'\in Y$ attached to $L(H)$ as described in 6.1 (outcome 5 of `crst_6_1b`).
--
--   This is the part of the source's proof of 6.1 consisting of claims (8)–(13) (the case "$Q$ is even"), using claim (1).
--
--   **Formalization Note** Appearances are encoded by rung lists (definition `SPGT_LineGraph`): `R u v` is the induced path of $G$ formed by the edges of the branch $B_{uv}$ of $H$. An antipath is an induced path of $\overline G$, listed as `Q`; `Q.tail` and `Q.dropLast` are $Y\setminus\{y_1\}$ and $Y\setminus\{y_2\}$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, pp. 86-92, proof of Theorem 6.1, claims (1), (8)-(13), pp. 89-92

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem lemma_6_1_even {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (Y : Set V)
    (Q : List V) (hQ : IsInducedPath Gᶜ Q) (hQ2 : 2 ≤ Q.length) (hQY : ∀ y, y ∈ Y ↔ y ∈ Q) (hYm : ∀ y ∈ Y, IsMajor J G (appS R) (appN J R) y)
    (hX : ¬ Saturates J (appS R) (appN J R) {x | IsCompleteTo G x Y})
    (hS1 : Saturates J (appS R) (appN J R) {x | IsCompleteTo G x {y | y ∈ Q.tail}})
    (hS2 : Saturates J (appS R) (appN J R) {x | IsCompleteTo G x {y | y ∈ Q.dropLast}})
    (heven : Even (Q.length - 1)) :
    ((IsK33Graph J ∨ IsK4Graph J) ∧ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R') ∨
    (IsK33Graph J ∧ IsDegenerateApp J R ∧ (EnlargementAppears J G ∨ EnlargementAppears J Gᶜ)) ∨
    ((IsK33Graph J ∨ IsK4Graph J) ∧ IsDegenerateApp J R ∧ AppearsK4Nondegenerate Gᶜ) ∨
    (IsK4Graph J ∧ (appVerts J R).ncard = 8) ∨
    (IsK4Graph J ∧ IsDegenerateApp J R ∧
      ∃ w₁ w₂ w₃ w₄ : W, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₃ ≠ w₄ ∧
      ∃ ea eb ec ed p q r s : V,
        R w₁ w₂ = [ea] ∧ R w₂ w₃ = [eb] ∧ R w₃ w₄ = [ec] ∧ R w₄ w₁ = [ed] ∧
        (R w₂ w₄).head? = some p ∧ (R w₃ w₁).head? = some q ∧
        (R w₄ w₂).head? = some r ∧ (R w₁ w₃).head? = some s ∧
        ∃ y ∈ Y, ∃ y' ∈ Y, y ≠ y' ∧ ¬ G.Adj y y' ∧
          G.Adj y ea ∧ G.Adj y eb ∧ G.Adj y ed ∧ G.Adj y q ∧ G.Adj y r ∧
          (∀ x ∈ appVerts J R, G.Adj y x →
            x = ea ∨ x = eb ∨ x = ec ∨ x = ed ∨ x = q ∨ x = r) ∧
          G.Adj y' eb ∧ G.Adj y' ec ∧ G.Adj y' ed ∧ G.Adj y' p ∧ G.Adj y' s ∧
          (∀ x ∈ appVerts J R, G.Adj y' x →
            x = ea ∨ x = eb ∨ x = ec ∨ x = ed ∨ x = p ∨ x = s)) := by sorry

end SPGT.S58

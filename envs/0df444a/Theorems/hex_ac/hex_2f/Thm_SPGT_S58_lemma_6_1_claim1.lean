-- Prove2me | Theorems.hex_ac.hex_2f.Thm_SPGT_S58_lemma_6_1_claim1
-- name    : SPGT.S58.lemma_6_1_claim1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-29T12:06:43.594452+00:00
-- url     : https://prove2.me/theorems/ac2faff6-bc23-4c3b-b4ec-701ee4a18235
-- title:
--   CRST 6.1, claim (1): the four branch-vertices form a 4-cycle containing $X$
-- statement:
--   Throughout, $G$ is a Berge graph, $J$ is a 3-connected graph and $L(H)$ is an appearance of $J$ in $G$ (given by rungs $R_{uv}$, so that the edges of the bipartite subdivision $H$ of $J$ are the vertices of $L(H)$). The set $Y$ is the vertex set of an induced path $Q$ of $\overline G$ (an antipath of $G$) with ends $y_1$ (first) and $y_2$ (last) and at least two vertices; every $y\in Y$ is major. Let $X$ be the set of $Y$-complete vertices of $L(H)$ and, for $i=1,2$, let $X\cup X_i$ be the set of $(Y\setminus\{y_i\})$-complete vertices of $L(H)$; we assume $X\cup X_1$ and $X\cup X_2$ both saturate $L(H)$, and that $X$ does not saturate $L(H)$.
--
--   Suppose $J=K_4$ and the four branch-vertices $w_1,w_2,w_3,w_4$ of $H$ form a 4-cycle $C$ of $H$ with edges $e_a=w_1w_2$, $e_b=w_2w_3$, $e_c=w_3w_4$, $e_d=w_4w_1$ (branches of length one), and $X$ consists of at most three edges of $C$. Then the conclusion of the corrected 6.1 holds:
--
--   1. $J\in\{K_{3,3},K_4\}$ and some appearance of $J$ in $G$ is overshadowed; or
--   2. $J=K_{3,3}$, $L(H)$ is degenerate and a $J$-enlargement appears in $G$ or in $\overline G$; or
--   3. $J\in\{K_{3,3},K_4\}$, $L(H)$ is degenerate and $K_4$ has a nondegenerate appearance in $\overline G$; or
--   4. $J=K_4$ and $|V(H)|=6$; or
--   5. $J=K_4$, $L(H)$ is degenerate, and there are nonadjacent $y,y'\in Y$ whose neighbourhoods in $L(H)$ are as in the fifth outcome of 6.1.
--
--   This is claim (1) in the proof of CRST 6.1 (used in both the odd and the even case).
--
--   **Formalization Note.** $|V(H)|=6$ is expressed as $|V(L(H))|=|E(H)|=8$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, pp. 86-87, proof of 6.1, claim (1)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem lemma_6_1_claim1 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (Y : Set V)
    (Q : List V) (hQ : IsInducedPath Gᶜ Q) (hQ2 : 2 ≤ Q.length) (hQY : ∀ y, y ∈ Y ↔ y ∈ Q) (hYm : ∀ y ∈ Y, IsMajor J G (appS R) (appN J R) y)
    (hX : ¬ Saturates J (appS R) (appN J R) {x | IsCompleteTo G x Y})
    (hS1 : Saturates J (appS R) (appN J R) {x | IsCompleteTo G x {y | y ∈ Q.tail}})
    (hS2 : Saturates J (appS R) (appN J R) {x | IsCompleteTo G x {y | y ∈ Q.dropLast}})
    (hK4 : IsK4Graph J) (w₁ w₂ w₃ w₄ : W) (hw : w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₃ ≠ w₄)
    (ea eb ec ed : V) (hra : R w₁ w₂ = [ea]) (hrb : R w₂ w₃ = [eb]) (hrc : R w₃ w₄ = [ec]) (hrd : R w₄ w₁ = [ed])
    (hXC : ∀ x ∈ appVerts J R, IsCompleteTo G x Y → x = ea ∨ x = eb ∨ x = ec ∨ x = ed)
    (hX3 : ¬ (IsCompleteTo G ea Y ∧ IsCompleteTo G eb Y ∧ IsCompleteTo G ec Y ∧ IsCompleteTo G ed Y)) :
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

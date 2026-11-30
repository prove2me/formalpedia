-- Prove2me | Theorems.hex_7c.hex_a3.Thm_SPGT_S58_lemma_6_1_minimal
-- name    : SPGT.S58.lemma_6_1_minimal
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-29T11:25:59.551286+00:00
-- url     : https://prove2.me/theorems/7ca3dd76-e769-5e62-b008-85e60068dc16
-- title:
--   CRST 6.1 for a minimal anticonnected set $Y$
-- statement:
--   Let $G$ be Berge, $L(H)$ an appearance in $G$ of a 3-connected graph $J$, and $Y$ a set of major vertices (vertices outside $L(H)$ whose neighbours saturate $L(H)$) such that the set $X$ of $Y$-complete vertices does not saturate $L(H)$. Assume moreover that $Y$ is anticonnected and minimal with these properties: for every anticonnected proper subset $Z\subsetneq Y$, the set of $Z$-complete vertices saturates $L(H)$. Then then one of the outcomes of the corrected 6.1 holds: (1) $J\in\{K_{3,3},K_4\}$ and some appearance of $J$ in $G$ is overshadowed; (2) $J=K_{3,3}$, $L(H)$ is degenerate and a $J$-enlargement appears in $G$ or in $\overline G$; (3) $J\in\{K_{3,3},K_4\}$, $L(H)$ is degenerate and $K_4$ has a nondegenerate appearance in $\overline G$; (4) $J=K_4$ and $|V(L(H))|=8$; (5) $J=K_4$, $L(H)$ is degenerate and there are nonadjacent $y,y'\in Y$ attached to $L(H)$ as described in 6.1 (outcome 5 of `crst_6_1b`).
--
--   This is the first reduction in the source's proof of 6.1 ("we may assume that $Y$ is minimal"); 6.1 follows from it by induction on $|Y|$.
--
--   **Formalization Note** Appearances are encoded by rung lists (definition `SPGT_LineGraph`): `R u v` is the induced path of $G$ formed by the edges of the branch $B_{uv}$ of $H$. An antipath is an induced path of $\overline G$, listed as `Q`; `Q.tail` and `Q.dropLast` are $Y\setminus\{y_1\}$ and $Y\setminus\{y_2\}$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, pp. 86-92, proof of Theorem 6.1, p. 86 first paragraph

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem lemma_6_1_minimal {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (Y : Set V)
    (hY : IsConnectedSet Gᶜ Y) (hYm : ∀ y ∈ Y, IsMajor J G (appS R) (appN J R) y)
    (hX : ¬ Saturates J (appS R) (appN J R) {x | IsCompleteTo G x Y})
    (hmin : ∀ Z : Set V, Z ⊆ Y → Z ≠ Y → IsConnectedSet Gᶜ Z →
      Saturates J (appS R) (appN J R) {x | IsCompleteTo G x Z}) :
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

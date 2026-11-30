-- Prove2me | Theorems.hex_4d.hex_e9.Thm_SPGT_S58_lemma_6_1_claim1_c
-- name    : SPGT.S58.lemma_6_1_claim1_c
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:38:25.010291+00:00
-- url     : https://prove2.me/theorems/4de969d3-1eb6-4c6b-a22e-8242fa55772c
-- title:
--   CRST 6.1, claim (1): the 4-cycle configuration
-- statement:
--   Let $G$ be Berge and let $L(H)$ be an appearance (rungs $R$) of a 3-connected graph $J$ in $G$. Let $Y=V(Q)$ for an antipath $Q$ with at least two vertices, and suppose:
--
--   1. every vertex of $Y$ is major;
--   2. the set $X$ of $Y$-complete vertices of $L(H)$ does not saturate $L(H)$;
--   3. the $(Y\setminus\{y_1\})$-complete vertices and the $(Y\setminus\{y_2\})$-complete vertices of $L(H)$ do saturate it, where $y_1,y_2$ are the ends of $Q$.
--
--   Suppose further that $J=K_4$, that the four branch vertices $w_1,w_2,w_3,w_4$ of $H$ form a 4-cycle whose four branches have length one, with edges $a,b,c,d$ in order, and that $X$ consists of at most three of $a,b,c,d$. Then either
--
--   - $|V(L(H))|=8$ (that is, $|V(H)|=6$), or
--   - the fifth outcome of 6.1 holds: $L(H)$ is degenerate and there are nonadjacent $y,y'\in Y$ whose neighbours in $L(H)$ are $a,b,d,q,r$ (and possibly $c$), respectively $b,c,d,p,s$ (and possibly $a$).
--
--   This is claim (1) in the proof of 6.1. It applies to antipaths of either parity, and its conclusion lies in the outcome set of the faithful statement of 6.1.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, Section 6, proof of 6.1, claim (1), pp. 86-87

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem lemma_6_1_claim1_c {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (Y : Set V)
    (Q : List V) (hQ : IsInducedPath Gᶜ Q) (hQ2 : 2 ≤ Q.length) (hQY : ∀ y, y ∈ Y ↔ y ∈ Q) (hYm : ∀ y ∈ Y, IsMajor J G (appS R) (appN J R) y)
    (hX : ¬ Saturates J (appS R) (appN J R) {x | IsCompleteTo G x Y})
    (hS1 : Saturates J (appS R) (appN J R) {x | IsCompleteTo G x {y | y ∈ Q.tail}})
    (hS2 : Saturates J (appS R) (appN J R) {x | IsCompleteTo G x {y | y ∈ Q.dropLast}})
    (hK4 : IsK4Graph J) (w₁ w₂ w₃ w₄ : W) (hw : w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₃ ≠ w₄)
    (ea eb ec ed : V) (hra : R w₁ w₂ = [ea]) (hrb : R w₂ w₃ = [eb]) (hrc : R w₃ w₄ = [ec]) (hrd : R w₄ w₁ = [ed])
    (hXC : ∀ x ∈ appVerts J R, IsCompleteTo G x Y → x = ea ∨ x = eb ∨ x = ec ∨ x = ed)
    (hX3 : ¬ (IsCompleteTo G ea Y ∧ IsCompleteTo G eb Y ∧ IsCompleteTo G ec Y ∧ IsCompleteTo G ed Y)) :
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

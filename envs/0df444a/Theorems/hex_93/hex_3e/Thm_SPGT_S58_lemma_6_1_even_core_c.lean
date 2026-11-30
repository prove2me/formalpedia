-- Prove2me | Theorems.hex_93.hex_3e.Thm_SPGT_S58_lemma_6_1_even_core_c
-- name    : SPGT.S58.lemma_6_1_even_core_c
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:37:57.433139+00:00
-- url     : https://prove2.me/theorems/933e0226-539e-5d5e-b41f-a4c526b5a67f
-- title:
--   CRST 6.1, even antipath, claims (10)-(13)
-- statement:
--   This lemma is the setting of the proof of 6.1 after reduction to a minimal $Y$, in the case where the antipath $Q$ joining the ends $y_1,y_2$ of $Y$ has an even number of edges. Here $G$ is Berge, $L(H)$ (rungs $R$) is an appearance of a 3-connected $J$, every vertex of $Y=V(Q)$ is major, the $Y$-complete vertices $X$ do not saturate $L(H)$, and the $(Y\setminus\{y_i\})$-complete vertices do saturate it. Assume also the conclusions of claims (8) and (9):
--
--   - (8) every edge of $X_1$ meets every edge of $X_2$;
--   - (9) for each $W\in\{X,X\cup X_1,X\cup X_2\}$, every member of $W$ is adjacent (or equal) to both of the first two, or both of the last two, vertices of any even induced path of $L(H)$ with at least four vertices whose ends are in $W$ and whose interior is not.
--
--   Then one of the following holds:
--
--   1. $J\in\{K_{3,3},K_4\}$ and some branch of $H$ has odd length at least $3$;
--   2. $J=K_4$, $L(H)$ is degenerate, and $L(H)$ contains the configuration of claim (12) for $K_4$, namely vertices $e_1,d_2\in X_1$, $e_2,d_1\in X_2$, $f_1,f_2,e_3\in X$ with the adjacencies of `lemma_6_1_os_K4` and an edge $g$ disjoint from $e_1,d_2,e_2,d_1$;
--   3. $J=K_{3,3}$, $L(H)$ is degenerate, and its nine vertices $\varepsilon_{ij}$ (forming $L(K_{3,3})$) have the types of `lemma_6_1_os_K33`;
--   4. $J=K_4$ and $|V(L(H))|=8$;
--   5. the hypotheses of claim (1) hold: $J=K_4$, the branch vertices form a 4-cycle of length-one branches, and $X$ consists of at most three of its edges.
--
--   **Formalization Note** The vertex types are expressed relative to $Q$: type $X_1$ is "not in $Q$, adjacent to every vertex of $Q$ but the first, nonadjacent to the first"; type $X_2$ is the same with the last vertex; type $X$ is adjacent to all of $Q$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, Section 6, proof of 6.1, claims (10)-(13), pp. 90-92

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem lemma_6_1_even_core_c {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (Y : Set V)
    (Q : List V) (hQ : IsInducedPath Gᶜ Q) (hQ2 : 2 ≤ Q.length) (hQY : ∀ y, y ∈ Y ↔ y ∈ Q) (hYm : ∀ y ∈ Y, IsMajor J G (appS R) (appN J R) y)
    (hX : ¬ Saturates J (appS R) (appN J R) {x | IsCompleteTo G x Y})
    (hS1 : Saturates J (appS R) (appN J R) {x | IsCompleteTo G x {y | y ∈ Q.tail}})
    (hS2 : Saturates J (appS R) (appN J R) {x | IsCompleteTo G x {y | y ∈ Q.dropLast}})
    (heven : Even (Q.length - 1))
    (h8 : ∀ h₁ ∈ appVerts J R, ∀ h₂ ∈ appVerts J R, IsCompleteTo G h₁ {y | y ∈ Q.tail} →
      ¬ IsCompleteTo G h₁ Y → IsCompleteTo G h₂ {y | y ∈ Q.dropLast} → ¬ IsCompleteTo G h₂ Y →
      G.Adj h₁ h₂)
    (h9 : ∀ Z : Set V, (Z = Y ∨ Z = {y | y ∈ Q.tail} ∨ Z = {y | y ∈ Q.dropLast}) →
      ∀ P : List V, IsInducedPath G P → (∀ x ∈ P, x ∈ appVerts J R) → 4 ≤ P.length →
      Even P.length → (∀ x ∈ P.head?, IsCompleteTo G x Z) → (∀ x ∈ P.getLast?, IsCompleteTo G x Z) →
      (∀ x ∈ P.tail.dropLast, ¬ IsCompleteTo G x Z) →
      ∀ f ∈ appVerts J R, IsCompleteTo G f Z →
        (∀ x ∈ P.take 2, f = x ∨ G.Adj f x) ∨ (∀ x ∈ P.reverse.take 2, f = x ∨ G.Adj f x)) :
    ((IsK33Graph J ∨ IsK4Graph J) ∧
      ∃ c₁ c₂, J.Adj c₁ c₂ ∧ Odd (R c₁ c₂).length ∧ 3 ≤ (R c₁ c₂).length) ∨
    (IsK4Graph J ∧ IsDegenerateApp J R ∧
      ∃ e₁ d₂ e₂ d₁ f₁ f₂ e₃ g : V,
        (∀ x ∈ [e₁, d₂], x ∉ Q ∧ (∀ y ∈ Q.tail, G.Adj x y) ∧ ∀ y ∈ Q.head?, ¬ G.Adj x y) ∧
        (∀ x ∈ [e₂, d₁], x ∉ Q ∧ (∀ y ∈ Q.dropLast, G.Adj x y) ∧ ∀ y ∈ Q.getLast?, ¬ G.Adj x y) ∧
        (∀ x ∈ [f₁, f₂, e₃], x ∉ Q ∧ ∀ y ∈ Q, G.Adj x y) ∧
        (e₁ ≠ d₂ ∧ e₂ ≠ d₁ ∧ f₁ ≠ e₃ ∧ f₂ ≠ e₃) ∧
        (G.Adj e₁ d₁ ∧ G.Adj e₁ e₂ ∧ G.Adj e₁ f₁ ∧ G.Adj e₁ e₃ ∧ G.Adj f₂ d₂ ∧ G.Adj f₂ e₂ ∧
          G.Adj f₂ f₁ ∧ G.Adj d₂ d₁ ∧ G.Adj d₂ e₂ ∧ G.Adj d₁ f₁ ∧ G.Adj e₂ e₃) ∧
        (¬ G.Adj e₁ d₂ ∧ ¬ G.Adj e₁ f₂ ∧ ¬ G.Adj d₂ f₁ ∧ ¬ G.Adj d₂ e₃ ∧ ¬ G.Adj e₂ d₁ ∧
          ¬ G.Adj e₂ f₁ ∧ ¬ G.Adj d₁ f₂ ∧ ¬ G.Adj d₁ e₃ ∧ ¬ G.Adj f₁ e₃ ∧ ¬ G.Adj f₂ e₃) ∧
        (∀ x ∈ [e₁, d₂, e₂, d₁], g ≠ x ∧ ¬ G.Adj g x)) ∨
    (IsK33Graph J ∧ IsDegenerateApp J R ∧
      ∃ ε : Fin 3 → Fin 3 → V, (∀ i j k l, ε i j = ε k l → i = k ∧ j = l) ∧
        (∀ i j k l, G.Adj (ε i j) (ε k l) ↔ (i = k ∨ j = l) ∧ ¬ (i = k ∧ j = l)) ∧
        (∀ x ∈ [ε 0 0, ε 1 1], x ∉ Q ∧ (∀ y ∈ Q.tail, G.Adj x y) ∧ ∀ y ∈ Q.head?, ¬ G.Adj x y) ∧
        (∀ x ∈ [ε 0 1, ε 1 0], x ∉ Q ∧ (∀ y ∈ Q.dropLast, G.Adj x y) ∧ ∀ y ∈ Q.getLast?, ¬ G.Adj x y) ∧
        (∀ x ∈ [ε 0 2, ε 1 2, ε 2 0, ε 2 1], x ∉ Q ∧ ∀ y ∈ Q, G.Adj x y)) ∨
    (IsK4Graph J ∧ (appVerts J R).ncard = 8) ∨
    (IsK4Graph J ∧ ∃ w₁ w₂ w₃ w₄ : W, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₃ ≠ w₄ ∧
      ∃ ea eb ec ed : V,
        R w₁ w₂ = [ea] ∧ R w₂ w₃ = [eb] ∧ R w₃ w₄ = [ec] ∧ R w₄ w₁ = [ed] ∧
        (∀ x ∈ appVerts J R, IsCompleteTo G x Y → x = ea ∨ x = eb ∨ x = ec ∨ x = ed) ∧
        ¬ (IsCompleteTo G ea Y ∧ IsCompleteTo G eb Y ∧ IsCompleteTo G ec Y ∧ IsCompleteTo G ed Y)) := by sorry

end SPGT.S58

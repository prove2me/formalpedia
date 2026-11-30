-- Prove2me | Theorems.hex_74.hex_ec.Thm_SPGT_S58_lemma_6_1_even_core
-- name    : SPGT.S58.lemma_6_1_even_core
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-29T12:06:38.954252+00:00
-- url     : https://prove2.me/theorems/74ec44b4-b22c-5e3e-8911-289874b018cc
-- title:
--   CRST 6.1, even case: claims (10)–(13) on the structure of $H$
-- statement:
--   Throughout, $G$ is a Berge graph, $J$ is a 3-connected graph and $L(H)$ is an appearance of $J$ in $G$ (given by rungs $R_{uv}$, so that the edges of the bipartite subdivision $H$ of $J$ are the vertices of $L(H)$). The set $Y$ is the vertex set of an induced path $Q$ of $\overline G$ (an antipath of $G$) with ends $y_1$ (first) and $y_2$ (last) and at least two vertices; every $y\in Y$ is major. Let $X$ be the set of $Y$-complete vertices of $L(H)$ and, for $i=1,2$, let $X\cup X_i$ be the set of $(Y\setminus\{y_i\})$-complete vertices of $L(H)$; we assume $X\cup X_1$ and $X\cup X_2$ both saturate $L(H)$, that $X$ does not saturate $L(H)$, and that $Q$ has an even number of edges. Assume moreover the conclusions of claims (8) and (9) of the proof of CRST 6.1:
--
--   (8) every vertex of $X_1$ is adjacent in $G$ to every vertex of $X_2$;
--
--   (9) for each $W\in\{X,X\cup X_1,X\cup X_2\}$ and each even track $T$ of $H$ of length $\ge 4$ whose end-edges are in $W$ and whose internal edges are not, every edge of $H$ in $W$ is incident with a penultimate vertex of $T$.
--
--   Then one of the following holds:
--
--   1. $J\in\{K_{3,3},K_4\}$ and some branch of $H$ has odd length $\ge 3$;
--   2. $J\in\{K_{3,3},K_4\}$, $L(H)$ is degenerate, and there are edges $e_1,d_2\in X_1$, $e_2,d_1\in X_2$, $f_1,f_2,e_3\in X$ of $H$ meeting exactly as the edges $e_1=bb_1$, $d_2=vb_2$, $e_2=bb_2$, $d_1=vb_1$, $f_1=ub_1$, $f_2=ub_2$, $e_3=bb_3$ do (the configuration at the end of claim (12));
--   3. $J=K_4$ and $|V(H)|=6$;
--   4. $J=K_4$, the branch-vertices of $H$ form a 4-cycle $C$ and $X$ consists of at most three edges of $C$ (the hypothesis of claim (1)).
--
--   This packages claims (10)–(13) of the proof of CRST 6.1 (even case), which are combinatorial arguments about $H$; the outcomes are then turned into the conclusions of 6.1 by an overshadowing argument, the complement construction, and claim (1).
--
--   **Formalization Note.** Tracks of $H$ are the induced paths of $G$ inside $L(H)$; $|V(H)|=6$ is expressed as $|V(L(H))|=8$; edges of $H$ meet iff they are equal or adjacent in $G$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, pp. 90-92, proof of 6.1, claims (10)-(13)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem lemma_6_1_even_core {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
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
    ((IsK33Graph J ∨ IsK4Graph J) ∧ IsDegenerateApp J R ∧
      ∃ e₁ d₂ e₂ d₁ f₁ f₂ e₃ : V,
        (∀ x ∈ [e₁, d₂, e₂, d₁, f₁, f₂, e₃], x ∈ appVerts J R) ∧
        (∀ x ∈ [e₁, d₂], IsCompleteTo G x {y | y ∈ Q.tail} ∧ ¬ IsCompleteTo G x Y) ∧
        (∀ x ∈ [e₂, d₁], IsCompleteTo G x {y | y ∈ Q.dropLast} ∧ ¬ IsCompleteTo G x Y) ∧
        (∀ x ∈ [f₁, f₂, e₃], IsCompleteTo G x Y) ∧
        (e₁ ≠ d₂ ∧ e₂ ≠ d₁ ∧ f₁ ≠ e₃ ∧ f₂ ≠ e₃) ∧
        (G.Adj e₁ d₁ ∧ G.Adj e₁ e₂ ∧ G.Adj e₁ f₁ ∧ G.Adj e₁ e₃ ∧ G.Adj f₂ d₂ ∧ G.Adj f₂ e₂ ∧
          G.Adj f₂ f₁ ∧ G.Adj d₂ d₁ ∧ G.Adj d₂ e₂ ∧ G.Adj d₁ f₁ ∧ G.Adj e₂ e₃) ∧
        (¬ G.Adj e₁ d₂ ∧ ¬ G.Adj e₁ f₂ ∧ ¬ G.Adj d₂ f₁ ∧ ¬ G.Adj d₂ e₃ ∧ ¬ G.Adj e₂ d₁ ∧
          ¬ G.Adj e₂ f₁ ∧ ¬ G.Adj d₁ f₂ ∧ ¬ G.Adj d₁ e₃ ∧ ¬ G.Adj f₁ e₃ ∧ ¬ G.Adj f₂ e₃)) ∨
    (IsK4Graph J ∧ (appVerts J R).ncard = 8) ∨
    (IsK4Graph J ∧ ∃ w₁ w₂ w₃ w₄ : W, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₃ ≠ w₄ ∧
      ∃ ea eb ec ed : V,
        R w₁ w₂ = [ea] ∧ R w₂ w₃ = [eb] ∧ R w₃ w₄ = [ec] ∧ R w₄ w₁ = [ed] ∧
        (∀ x ∈ appVerts J R, IsCompleteTo G x Y → x = ea ∨ x = eb ∨ x = ec ∨ x = ed) ∧
        ¬ (IsCompleteTo G ea Y ∧ IsCompleteTo G eb Y ∧ IsCompleteTo G ec Y ∧ IsCompleteTo G ed Y)) := by sorry

end SPGT.S58

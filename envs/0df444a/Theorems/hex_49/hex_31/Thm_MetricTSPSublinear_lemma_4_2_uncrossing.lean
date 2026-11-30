-- Prove2me | Theorems.hex_49.hex_31.Thm_MetricTSPSublinear_lemma_4_2_uncrossing
-- name    : MetricTSPSublinear.lemma_4_2_uncrossing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:40:14.739304+00:00
-- url     : https://prove2.me/theorems/49317f43-1353-5a29-a78c-d57d66618bf4
-- title:
--   Lemma 4.2: one uncrossing step keeps the dual feasible and decreases $\Phi$
-- statement:
--   The uncrossing step in the proof of **Lemma 4.2** of Azarmehr–Behnezhad: "there are sets $A$ and $B$ with positive $y'$-values such that $A\cap B\ne\emptyset$, and neither is contained in the other. Let $\delta=\min(y'_A,y'_B)$. We obtain another dual solution $y''$ by decreasing $y'_A$ and $y'_B$ by $\delta$, and increasing $y'_{A\cup B}$ and $y'_{A\cap B}$ by $\delta$ … It can be seen that $y''$ is feasible, $|y''|=|y'|$, and $\Phi(y'')<\Phi(y')$", where $\Phi(y)=\sum_Ay_A\,|A|\,(n-|A|)$.
--
--   **Setting.**
--
--   1. $V$ is a finite set with $n=|V|$, and $y\ge0$ assigns a weight to every subset of $V$.
--   2. $A,B\subseteq V$ cross: $A\not\subseteq B$, $B\not\subseteq A$, and $A\cap B\ne\emptyset$.
--   3. $0<\delta\le\min(y_A,y_B)$.
--   4. $y''$ is obtained from $y$ by subtracting $\delta$ at $A$ and at $B$ and adding $\delta$ at $A\cup B$ and at $A\cap B$.
--
--   **Claim.**
--
--   1. $y''\ge0$.
--   2. $\sum_Cy''_C=\sum_Cy_C$.
--   3. For every pair $u,v$, the load on the pair does not increase:
--   $$\sum_{C:\,|C\cap\{u,v\}|=1}y''_C\le\sum_{C:\,|C\cap\{u,v\}|=1}y_C .$$
--   So $y''$ satisfies every dual constraint of (5) that $y$ satisfies.
--   4. The potential strictly decreases:
--   $$\sum_Cy''_C\,|C|(n-|C|)<\sum_Cy_C\,|C|(n-|C|).$$
--
--   Repeating the step until the support is laminar turns any feasible dual into a laminar one of the same value. This is how Lemma 4.2 represents dual solutions by dominated Steiner trees.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 4.1, proof of Lemma 4.2, uncrossing paragraph (p.13)

import Mathlib

namespace MetricTSPSublinear

theorem lemma_4_2_uncrossing {V : Type} [Fintype V] [DecidableEq V] (y : Finset V → ℝ) (A B : Finset V) (δ : ℝ)
    (hy : ∀ C, 0 ≤ y C) (hδ : 0 < δ) (hδA : δ ≤ y A) (hδB : δ ≤ y B)
    (hAB : ¬ A ⊆ B) (hBA : ¬ B ⊆ A) (hint : (A ∩ B).Nonempty) :
    let y₂ : Finset V → ℝ := fun C => y C - (if C = A then δ else 0) - (if C = B then δ else 0) +
      (if C = A ∪ B then δ else 0) + (if C = A ∩ B then δ else 0)
    (∀ C, 0 ≤ y₂ C) ∧ ∑ C, y₂ C = ∑ C, y C ∧
    (∀ u v, ∑ C, (if (u ∈ C) ≠ (v ∈ C) then y₂ C else 0) ≤ ∑ C, (if (u ∈ C) ≠ (v ∈ C) then y C else 0)) ∧
    ∑ C, y₂ C * ((C.card : ℝ) * (Fintype.card V - C.card)) <
      ∑ C, y C * ((C.card : ℝ) * (Fintype.card V - C.card)) := by sorry

end MetricTSPSublinear

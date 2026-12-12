-- Prove2me | Theorems.hex_9e.hex_9f.Thm_RandAKR_lemma_14
-- name    : RandAKR.lemma_14
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:24:12.595387+00:00
-- url     : https://prove2.me/theorems/9e9fcd6b-4a9a-568c-8899-bc91c1488b3d
-- title:
--   Lemma 14 — separated neighbourhoods occur on at most one sign
-- statement:
--   Throughout, $g$ is a nontrivial increasing property of bipartite graphs with $p$ rows and $q$ columns, $p\le q$, invariant under independent row and column permutations. Write $T=R_{1/3}(g)$, $g^*$ for the dual, $a=\lceil p/\sqrt q\rceil$ and $b=\lceil\sqrt q\rceil$. The two *signs* are $g$ and $g^*$.
--
--   A *symmetric restriction* leaves free the cells of a rectangle $A\times B$, fixes all other cells, and is invariant under every permutation of the free rows $A$ and of the free columns $B$. It is *linear* if $|A|\ge\alpha p$ and $|B|\ge\alpha q$ for a fixed $\alpha>0$. A *line* is a row or a column. For a set $X$ of lines and a graph $P$, $N_P[X]$ is $X$ together with all lines that share a cell of $P$ with a line of $X$.
--
--   Fix $\alpha>0$. There are $\delta>0$ and $\eta>0$ such that, whenever $T\le\delta\,p\sqrt q$, in every symmetric restriction with $|A|\ge\alpha p$ free rows and $|B|\ge\alpha q$ free columns, at most one sign accepts a graph $P$ with the following property. There are sets $X$ and $Y$ of free lines, each with $a$ rows and $b$ columns, such that
--   $$N_P[X]\cap N_P[Y]=\varnothing ,$$
--   and each of $N_P[X]$, $N_P[Y]$ contains at most $\eta p$ rows and at most $\eta q$ columns.
--
--   Lemma 16 obtains its contradiction by producing such graphs on both signs.
--
--   **Formalization Note** The paper's "negligible" line sets, with $o(p)$ rows and $o(q)$ columns, are stated with the explicit fraction $\eta$, which depends only on $\alpha$. The restriction is not assumed nonconstant. As in the paper, this is a step of a proof by contradiction: Theorem 2 implies that for small $\delta$ no such $g$ exists.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 9, Lemma 14, with the conventions of Section 6 (p. 8)

import Mathlib
import Definitions.hex_ea.hex_55.Def_RandAKR_Bipartite

namespace RandAKR
theorem lemma_14 (α : ℝ) (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧
      ∀ (p q : ℕ) (g : Set (Fin p × Fin q) → Bool), IsLowCostBip δ g →
      ∀ (ρ : Restriction (Set (Fin p × Fin q))) (A : Finset (Fin p)) (B : Finset (Fin q)),
        IsSymmetric g ρ A B → α * p ≤ A.card → α * q ≤ B.card →
        ¬ ∀ s : Bool, ∃ P, ρ.Accepts g s P ∧
          ∃ X₁ ⊆ A, ∃ X₂ ⊆ B, ∃ Y₁ ⊆ A, ∃ Y₂ ⊆ B,
            X₁.card = blockHeight p q ∧ X₂.card = blockWidth q ∧
            Y₁.card = blockHeight p q ∧ Y₂.card = blockWidth q ∧
            ((nbhdRows P X₁ X₂).ncard : ℝ) ≤ η * p ∧ ((nbhdCols P X₁ X₂).ncard : ℝ) ≤ η * q ∧
            ((nbhdRows P Y₁ Y₂).ncard : ℝ) ≤ η * p ∧ ((nbhdCols P Y₁ Y₂).ncard : ℝ) ≤ η * q ∧
            Disjoint (nbhdRows P X₁ X₂) (nbhdRows P Y₁ Y₂) ∧
            Disjoint (nbhdCols P X₁ X₂) (nbhdCols P Y₁ Y₂) := by sorry
end RandAKR

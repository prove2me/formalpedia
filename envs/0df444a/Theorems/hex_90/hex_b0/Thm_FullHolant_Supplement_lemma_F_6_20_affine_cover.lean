-- Prove2me | Theorems.hex_90.hex_b0.Thm_FullHolant_Supplement_lemma_F_6_20_affine_cover
-- name    : FullHolant.Supplement.lemma_F_6_20_affine_cover
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:17:18.458967+00:00
-- url     : https://prove2.me/theorems/90b00e83-2f5b-4f86-8c9d-584d23cfab03
-- title:
--   Lemma F.6.20 (step) — two proper affine subspaces of $\mathbb F_2^m$ cover it only as disjoint parallel hyperplanes
-- statement:
--   Let $V = \mathbb F_2^m$. Let $W_1, W_2 \subsetneq V$ be proper linear subspaces and $v_1, v_2 \in V$, so that $S_1 = v_1 + W_1$ and $S_2 = v_2 + W_2$ are proper affine subspaces. If
--   $$S_1 \cup S_2 = V,$$
--   then:
--
--   1. the two affine subspaces are disjoint, $S_1 \cap S_2 = \varnothing$;
--   2. both are hyperplanes, i.e. $2\,|W_1| = 2\,|W_2| = 2^m$.
--
--   In the proof of Lemma F.6.20 the supports of three binary matching products in a linear dependence are matching cosets. When no two supports coincide, each support is covered by its intersections with the other two. This lemma shows that such a cover forces the two intersections to be disjoint hyperplanes of the support, which leads to the four-variable exchange of matchings.
--
--   **Formalization Note.** The affine subspace $v + W$ is written as the set of $x$ with $x - v \in W$, and $|W|$ is `Nat.card W`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.20 ('Otherwise each S_i is the union of its intersections with the other two supports. Two proper affine subspaces cover an affine space only when they are disjoint parallel hyperplanes: each has at most half its points, so both must attain that bound. Thus the pairwise intersections are hyperplanes and the triple intersection is empty'), p.F-44 (PDF p.62).

import Mathlib

open Classical

namespace FullHolant.Supplement

theorem lemma_F_6_20_affine_cover (m : ℕ) (W₁ W₂ : Submodule (ZMod 2) (Fin m → ZMod 2))
    (v₁ v₂ : Fin m → ZMod 2) (h₁ : W₁ ≠ ⊤) (h₂ : W₂ ≠ ⊤)
    (hcov : ∀ x : Fin m → ZMod 2, x - v₁ ∈ W₁ ∨ x - v₂ ∈ W₂) :
    (∀ x : Fin m → ZMod 2, ¬ (x - v₁ ∈ W₁ ∧ x - v₂ ∈ W₂)) ∧
      2 * Nat.card W₁ = 2 ^ m ∧ 2 * Nat.card W₂ = 2 ^ m := by sorry

end FullHolant.Supplement

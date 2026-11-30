-- Prove2me | Theorems.hex_cd.hex_00.Thm_FullHolant_Supplement_lemma_F_6_20_cover
-- name    : FullHolant.Supplement.lemma_F_6_20_cover
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:38:26.27345+00:00
-- url     : https://prove2.me/theorems/cd00678a-3d0d-578a-b662-871adbb20022
-- title:
--   Lemma F.6.20 (covering step) — two proper affine subspaces cover only as disjoint halves
-- statement:
--   This is the counting step in the proof of Lemma F.6.20 (three matching products on a line).
--
--   1. **Covering by two halves.** Let $S$ be a finite set and $A, B \subseteq S$ with
--   $$2|A| \le |S|, \qquad 2|B| \le |S|, \qquad A \cup B = S.$$
--   Then $2|A| = 2|B| = |S|$ and $A \cap B = \emptyset$.
--   2. **Proper subgroups have at most half the points.** If $H < K$ are subgroups of a finite abelian group $G$ (for instance $\mathbb F_2$-subspaces of $\mathbb F_2^m$), then
--   $$2|H| \le |K|.$$
--
--   In the lemma, the supports $S_0, S_1, S_2$ are matching cosets, and each $S_i$ is covered by its intersections with the other two. Those intersections are cosets of proper subspaces of the translation space of $S_i$, so by item 2 each has at most half the points of $S_i$. Item 1 then forces both to be hyperplanes, and forces the two intersections to be disjoint, so the triple intersection is empty.
--
--   **Formalization Note.** Item 2 is stated for subgroups; a coset $a + H$ has the same cardinality as $H$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.20 ('Otherwise each S_i is the union of its intersections with the other two supports. Two proper affine subspaces cover an affine space only when they are disjoint parallel hyperplanes: each has at most half its points, so both must attain that bound. Thus the pairwise intersections are hyperplanes and the triple intersection is empty.'), p.F-44 (PDF p.62).

import Mathlib.GroupTheory.Index
import Mathlib.Data.Finset.Card

namespace FullHolant.Supplement

theorem lemma_F_6_20_cover :
    (∀ {α : Type} [DecidableEq α] (S A B : Finset α),
      2 * A.card ≤ S.card → 2 * B.card ≤ S.card → A ∪ B = S →
      2 * A.card = S.card ∧ 2 * B.card = S.card ∧ Disjoint A B) ∧
    (∀ {G : Type} [AddCommGroup G] [Finite G] (H K : AddSubgroup G), H < K →
      2 * Nat.card H ≤ Nat.card K) := by sorry

end FullHolant.Supplement

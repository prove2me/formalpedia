-- Prove2me | Theorems.hex_59.hex_ce.Thm_FullHolant_Supplement_lemma_F_6_24_pencil
-- name    : FullHolant.Supplement.lemma_F_6_24_pencil
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:07:43.25278+00:00
-- url     : https://prove2.me/theorems/59ce4159-18b5-51bb-beae-8408912ec333
-- title:
--   Lemma F.6.24 (pencil facts) — affine phase pencils and the support identity (F.28)
-- statement:
--   Let $A, B : Y \to \mathbb C$ be two coefficient arrays on a common index set $Y$, think of $A - sB$ as the phase pencil of contractions (F.26), and let $s \ne t$.
--
--   1. **Vanishing at two phases.** If $A - sB = 0$ and $A - tB = 0$, then $A = B = 0$.
--   2. **Support identity (F.28).**
--   $$\operatorname{supp}(A) \cup \operatorname{supp}(B) = \operatorname{supp}(A - sB) \cup \operatorname{supp}(A - tB).$$
--   3. **Union of two subgroups.** In an abelian group $G$, if a subgroup $W$ is contained in the union $U \cup V$ of two subgroups, then $W \le U$ or $W \le V$.
--
--   In the proof of Lemma F.6.24 (phase-independent matching), item 2 compares the supports of contractions at different phases. Item 3, applied to $\mathbb F_2$-linear matching cosets, shows that a third matching coset contained in the union of two others equals one of them, so all nonzero contractions on a pair share one perfect matching.
--
--   **Formalization Note.** Supports are sets of indices with nonzero value. Item 3 is stated for additive subgroups of an additive commutative group, which covers $\mathbb F_2$-subspaces.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.24 ('If A−sB and A−tB vanish at distinct phases, then A = B = 0 ... supp(A) ∪ supp(B) = supp(A−sB) ∪ supp(A−tB) (F.28), because a scalar affine polynomial cannot vanish at two phases unless both coefficients vanish ... A vector space contained in U ∪ V lies in one of them (otherwise sum vectors from its two exclusive parts)'), pp.F-47–F-48 (PDF pp.65–66).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_24_pencil
    {Y : Type} (A B : Y → ℂ) (s t : ℂ) (hst : s ≠ t) :
    ((∀ y, A y - s * B y = 0) → (∀ y, A y - t * B y = 0) → ∀ y, A y = 0 ∧ B y = 0) ∧
    ({y | A y ≠ 0} ∪ {y | B y ≠ 0} = {y | A y - s * B y ≠ 0} ∪ {y | A y - t * B y ≠ 0}) ∧
    (∀ (G : Type) [AddCommGroup G] (U V W : AddSubgroup G),
      (W : Set G) ⊆ (U : Set G) ∪ (V : Set G) → W ≤ U ∨ W ≤ V) := by sorry

end FullHolant.Supplement

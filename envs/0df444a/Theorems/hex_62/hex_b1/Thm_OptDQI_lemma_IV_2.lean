-- Prove2me | Theorems.hex_62.hex_b1.Thm_OptDQI_lemma_IV_2
-- name    : OptDQI.lemma_IV_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:56.503809+00:00
-- url     : https://prove2.me/theorems/62b10f04-083a-50dd-8701-b79917744500
-- title:
--   Lemma IV.2 — proxy expression for two-term mixed formulas
-- statement:
--   Let $k$ be a positive integer, $a_1,a_2\in\mathbb F_2^{2k}$ and $W\subseteq\mathbb F_2^{2k}$ a linear subspace, and put $A_1=a_1+W$, $A_2=a_2+W$. There exist two sets $B_1,B_2\subseteq\mathbb F_2^{2k}$, each either empty or affine, such that
--
--   $$
--   |A_1\cap R_k|+|A_2\cap S_k|=|B_1|+2\,|B_2\cap S_k|\qquad\text{and}\qquad |B_1|+|B_2|=|W|.
--   $$
--
--   The identity replaces a mixed count involving both $R_k$ and $S_k$ by counts involving $S_k$ only, which is what makes the induction of Lemma IV.3 close.
--
--   Differences from the source:
--   - encoding: $\mathbb F_2^{2k}$ with coordinates $x_1,\dots,x_{2k}$ and $S_k$ via $\sum_i x_ix_{i+k}$ → pairs $(x,y)\in\mathbb F_2^k\times\mathbb F_2^k$ with $y_i=x_{i+k}$, $R_k,S_k$ as in (10)-(11); reason: the paper's own equivalent form (10)-(11) of the same sets; same instances
--   - encoding: sets $B_1,B_2$ each either empty or affine → `B₁ B₂ : AffineSubspace` (Mathlib's `⊥` is the empty set); reason: Mathlib affine subspaces are exactly the empty set and the cosets of linear subspaces; same objects
--   - encoding: $A_i=a_i+W$ → `AffineSubspace.mk' aᵢ W`; reason: Mathlib's affine subspace through $a_i$ with direction $W$; same set
-- source:
--   Khattar, Shutty, Gidney, Zalcman, Yosri, Maslov, Babbush, Jordan, Verifiable Quantum Advantage via Optimized DQI Circuits, arXiv:2510.10967v2, p. 24, Lemma IV.2, eq. (40)

import Mathlib
import Definitions.hex_7a.hex_64.Def_OptDQI_Bent

namespace OptDQI

/-- Lemma IV.2 (Proxy expression for mixed recursive structure formulas with two terms;
arXiv:2510.10967v2, p. 24). Let $k$ be a positive integer, $a_1, a_2 \in \mathbb F_2^{2k}$ and $W$ a linear
subspace of $\mathbb F_2^{2k}$, $A_1 = a_1 + W$, $A_2 = a_2 + W$. There are sets $B_1, B_2 \subseteq
\mathbb F_2^{2k}$, each empty or affine (a Mathlib `AffineSubspace` may be `⊥ = ∅`), with
$|A_1 \cap R_k| + |A_2 \cap S_k| = |B_1| + 2|B_2 \cap S_k|$ (40) and $|B_1| + |B_2| = |W|$. -/
theorem lemma_IV_2 (k : ℕ) (hk : 1 ≤ k) (a₁ a₂ : V k) (W : Submodule (ZMod 2) (V k)) :
    ∃ B₁ B₂ : AffineSubspace (ZMod 2) (V k),
      ((AffineSubspace.mk' a₁ W : Set (V k)) ∩ Rset k).ncard +
          ((AffineSubspace.mk' a₂ W : Set (V k)) ∩ Sset k).ncard =
        (B₁ : Set (V k)).ncard + 2 * ((B₂ : Set (V k)) ∩ Sset k).ncard ∧
      (B₁ : Set (V k)).ncard + (B₂ : Set (V k)).ncard = (W : Set (V k)).ncard := by sorry

end OptDQI

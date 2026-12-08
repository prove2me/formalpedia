-- Prove2me | Theorems.hex_91.hex_71.Thm_OptDQI_lemma_E_3
-- name    : OptDQI.lemma_E_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:59.561485+00:00
-- url     : https://prove2.me/theorems/9171d6da-810b-5cef-82c5-09cfdee9422c
-- title:
--   Lemma E.3 — bounds for $\dim A=2k-1$
-- statement:
--   Let $k$ be a positive integer and $A\subseteq\mathbb F_2^{2k}$ a $(2k-1)$-dimensional affine subspace. Then
--
--   $$
--   |A\cap R_k|\le 2^{2k-2}+2^{k-1},\qquad |A\cap S_k|\le 2^{2k-2}.
--   $$
--
--   This is the case $d=2k-1$ of Theorem IV.4 and the codimension-one entry of the overlap table (A9).
--
--   Differences from the source:
--   - encoding: $\mathbb F_2^{2k}$ with coordinates $x_1,\dots,x_{2k}$ and $S_k$ via $\sum_i x_ix_{i+k}$ → pairs $(x,y)\in\mathbb F_2^k\times\mathbb F_2^k$ with $y_i=x_{i+k}$, $R_k,S_k$ as in (10)-(11); reason: the paper's own equivalent form (10)-(11) of the same sets; same instances
--   - encoding: a $d$-dimensional affine subspace $A$ of $\mathbb F_2^{2k}$ → a Mathlib `AffineSubspace` that is nonempty, with $\dim A$ the `finrank` of its direction; reason: Mathlib's affine subspaces include the empty one, which the paper's do not; nonemptiness is required, so the instances are the same
--   - encoding: $\dim A=2k-1$ → `finrank A.direction + 1 = 2k`; reason: avoids natural-number subtraction; same condition for $k\ge1$
-- source:
--   Khattar, Shutty, Gidney, Zalcman, Yosri, Maslov, Babbush, Jordan, Verifiable Quantum Advantage via Optimized DQI Circuits, arXiv:2510.10967v2, p. 51, Lemma E.3, eqs. (E8)-(E9)

import Mathlib
import Definitions.hex_7a.hex_64.Def_OptDQI_Bent

namespace OptDQI

/-- Lemma E.3 (arXiv:2510.10967v2, p. 51). For every positive integer $k$ and every nonempty affine
subspace $A \subseteq \mathbb F_2^{2k}$ of dimension $2k - 1$:
$|A \cap R_k| \le 2^{2k-2} + 2^{k-1}$ (E8) and $|A \cap S_k| \le 2^{2k-2}$ (E9). -/
theorem lemma_E_3 (k : ℕ) (hk : 1 ≤ k) (A : AffineSubspace (ZMod 2) (V k))
    (hA : (A : Set (V k)).Nonempty) (hdim : Module.finrank (ZMod 2) A.direction + 1 = 2 * k) :
    ((A : Set (V k)) ∩ Rset k).ncard ≤ 2 ^ (2 * k - 2) + 2 ^ (k - 1) ∧
      ((A : Set (V k)) ∩ Sset k).ncard ≤ 2 ^ (2 * k - 2) := by sorry

end OptDQI

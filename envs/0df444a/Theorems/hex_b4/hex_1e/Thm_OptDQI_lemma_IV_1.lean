-- Prove2me | Theorems.hex_b4.hex_1e.Thm_OptDQI_lemma_IV_1
-- name    : OptDQI.lemma_IV_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:58.84746+00:00
-- url     : https://prove2.me/theorems/b41ec4ec-b85a-5b4b-be41-d6edef6186f1
-- title:
--   Lemma IV.1 — recursive structure formulas for $A\cap R_k$ and $A\cap S_k$
-- statement:
--   Let $d\ge k>1$ be integers and $A$ a $d$-dimensional affine subspace of $\mathbb F_2^{2k}$. Let $F=\pi_1(A)\subseteq\mathbb F_2^2$ and, for $\sigma\in F$, $A'_\sigma=\pi_0(A\cap\pi_1^{-1}\{\sigma\})$. Then
--
--   $$
--   A\cap R_k=\bigsqcup_{\sigma\in F}\begin{cases}(A'_\sigma\cap S_{k-1})\otimes\sigma&\sigma=11\\(A'_\sigma\cap R_{k-1})\otimes\sigma&\sigma\ne11\end{cases}\qquad(15)
--   $$
--
--   $$
--   A\cap S_k=\bigsqcup_{\sigma\in F}\begin{cases}(A'_\sigma\cap R_{k-1})\otimes\sigma&\sigma=11\\(A'_\sigma\cap S_{k-1})\otimes\sigma&\sigma\ne11\end{cases}\qquad(16)
--   $$
--
--   where $F$ is an affine subspace of $\mathbb F_2^2$, and the sets $A'_\sigma\subseteq\pi_0(A)$ are affine subspaces of $\mathbb F_2^{2k-2}$ that are translates of one linear subspace $W'\subseteq\mathbb F_2^{2k-2}$ with $\dim W'=\dim A-\dim F$.
--
--   The formulas reduce intersections in dimension $2k$ to intersections in dimension $2k-2$ and drive the induction behind Theorem IV.4.
--
--   **Formalization Note** $\bigsqcup$ is stated as a union together with pairwise disjointness of the pieces. "$F$ is affine" is the existence of an affine subspace $F'$ of $\mathbb F_2^2$ with carrier $F$, and $\dim F=$ `finrank F'.direction`.
--
--   Differences from the source:
--   - encoding: $\mathbb F_2^{2k}$ with coordinates $x_1,\dots,x_{2k}$ and $S_k$ via $\sum_i x_ix_{i+k}$ → pairs $(x,y)\in\mathbb F_2^k\times\mathbb F_2^k$ with $y_i=x_{i+k}$, $R_k,S_k$ as in (10)-(11); reason: the paper's own equivalent form (10)-(11) of the same sets; same instances
--   - encoding: a $d$-dimensional affine subspace $A$ of $\mathbb F_2^{2k}$ → a Mathlib `AffineSubspace` that is nonempty, with $\dim A$ the `finrank` of its direction; reason: Mathlib's affine subspaces include the empty one, which the paper's do not; nonemptiness is required, so the instances are the same
--   - encoding: $k>1$, spaces $\mathbb F_2^{2k}$ and $\mathbb F_2^{2k-2}$ → $k=j+1$ with $j\ge1$, spaces `V (j+1)` and `V j`; reason: the projections $\pi_0,\pi_1$ and $\otimes$ are defined from `V (j+1)` to `V j` without casts; same instances
--   - encoding: $\dim W'=\dim A-\dim F$ → `finrank W' + finrank F'.direction = d`; reason: avoids natural-number subtraction; equivalent since both sides are natural numbers
-- source:
--   Khattar, Shutty, Gidney, Zalcman, Yosri, Maslov, Babbush, Jordan, Verifiable Quantum Advantage via Optimized DQI Circuits, arXiv:2510.10967v2, p. 22, Lemma IV.1, eqs. (15)-(16)

import Mathlib
import Definitions.hex_7a.hex_64.Def_OptDQI_Bent

namespace OptDQI

/-- Lemma IV.1 (Recursive Structure Formulas; arXiv:2510.10967v2, p. 22), stated with $k = j + 1$, so that
$k > 1$ is $j \ge 1$, $\mathbb F_2^{2k} = $ `V (j+1)` and $\mathbb F_2^{2k-2} = $ `V j`.
For $d \ge k > 1$ and a nonempty $d$-dimensional affine subspace $A \subseteq \mathbb F_2^{2k}$, with
$F = \pi_1(A)$ and $A'_\sigma = \pi_0(A \cap \pi_1^{-1}\{\sigma\})$:
(15) $A \cap R_k$ is the disjoint union over $\sigma \in F$ of $(A'_\sigma \cap S_{k-1}) \otimes \sigma$ if
$\sigma = 11$ and of $(A'_\sigma \cap R_{k-1}) \otimes \sigma$ otherwise;
(16) the same for $A \cap S_k$ with $R_{k-1}$ and $S_{k-1}$ exchanged;
$F$ is an affine subspace of $\mathbb F_2^2$, and the sets $A'_\sigma \subseteq \pi_0(A)$ ($\sigma \in F$) are
translates of one linear subspace $W' \subseteq \mathbb F_2^{2k-2}$ with $\dim W' = \dim A - \dim F$. -/
theorem lemma_IV_1 (j d : ℕ) (hj : 1 ≤ j) (hkd : j + 1 ≤ d)
    (A : AffineSubspace (ZMod 2) (V (j + 1))) (hA : (A : Set (V (j + 1))).Nonempty)
    (hdim : Module.finrank (ZMod 2) A.direction = d) :
    -- (15) and its disjointness
    ((A : Set (V (j + 1))) ∩ Rset (j + 1) =
        ⋃ σ ∈ pi1 '' (A : Set (V (j + 1))),
          tensorSet (if σ = ((1 : ZMod 2), (1 : ZMod 2)) then aPrime (A : Set (V (j + 1))) σ ∩ Sset j
            else aPrime (A : Set (V (j + 1))) σ ∩ Rset j) σ) ∧
    (pi1 '' (A : Set (V (j + 1)))).PairwiseDisjoint (fun σ =>
          tensorSet (if σ = ((1 : ZMod 2), (1 : ZMod 2)) then aPrime (A : Set (V (j + 1))) σ ∩ Sset j
            else aPrime (A : Set (V (j + 1))) σ ∩ Rset j) σ) ∧
    -- (16) and its disjointness
    ((A : Set (V (j + 1))) ∩ Sset (j + 1) =
        ⋃ σ ∈ pi1 '' (A : Set (V (j + 1))),
          tensorSet (if σ = ((1 : ZMod 2), (1 : ZMod 2)) then aPrime (A : Set (V (j + 1))) σ ∩ Rset j
            else aPrime (A : Set (V (j + 1))) σ ∩ Sset j) σ) ∧
    (pi1 '' (A : Set (V (j + 1)))).PairwiseDisjoint (fun σ =>
          tensorSet (if σ = ((1 : ZMod 2), (1 : ZMod 2)) then aPrime (A : Set (V (j + 1))) σ ∩ Rset j
            else aPrime (A : Set (V (j + 1))) σ ∩ Sset j) σ) ∧
    -- F is affine; the A'_σ are translates of one W' with dim W' = dim A - dim F
    (∃ F' : AffineSubspace (ZMod 2) (ZMod 2 × ZMod 2),
      (F' : Set (ZMod 2 × ZMod 2)) = pi1 '' (A : Set (V (j + 1))) ∧
      ∃ W' : Submodule (ZMod 2) (V j),
        Module.finrank (ZMod 2) W' + Module.finrank (ZMod 2) F'.direction = d ∧
        ∀ σ ∈ pi1 '' (A : Set (V (j + 1))),
          aPrime (A : Set (V (j + 1))) σ ⊆ pi0 '' (A : Set (V (j + 1))) ∧
          ∃ u : V j, aPrime (A : Set (V (j + 1))) σ = (fun w => u + w) '' (W' : Set (V j))) := by sorry

end OptDQI

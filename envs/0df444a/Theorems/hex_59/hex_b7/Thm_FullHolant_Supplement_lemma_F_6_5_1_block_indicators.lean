-- Prove2me | Theorems.hex_59.hex_b7.Thm_FullHolant_Supplement_lemma_F_6_5_1_block_indicators
-- name    : FullHolant.Supplement.lemma_F_6_5_1_block_indicators
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:33:56.373112+00:00
-- url     : https://prove2.me/theorems/59b7fbe3-4f27-51e9-a605-37024abf7176
-- title:
--   §F.6.5.1 — the inclusion-minimal nonzero vectors of $L_\pi$ are the block indicators; $P^{\mathsf T}XP = 2Z$
-- statement:
--   Let $\pi$ be a partition of a finite variable set $V$ into nonempty, pairwise disjoint blocks, and let $L_\pi = \operatorname{span}_{\mathbb F_2}\{\mathbf 1_C : C \in \pi\}$. Since the blocks are disjoint, the vector $\sum_{C \in S}\mathbf 1_C$ for a set $S \subseteq \pi$ of blocks is the indicator of the union $\bigcup S$, so the nonzero vectors of $L_\pi$ are the unions of nonempty sets of blocks.
--
--   1. Every block indicator is inclusion-minimal: if $S \subseteq \pi$ is nonempty and $\bigcup S \subseteq C$ for a block $C \in \pi$, then $\bigcup S = C$.
--   2. Every inclusion-minimal nonzero vector is a block indicator: if $S \subseteq \pi$ is nonempty and no union of a nonempty $S' \subseteq \pi$ is strictly contained in $\bigcup S$, then $\bigcup S = C$ for some $C \in \pi$.
--   3. For the Walsh matrix $P = \begin{pmatrix}1&1\\1&-1\end{pmatrix}$, one has $P^{\mathsf T}XP = 2Z$, with $X = \begin{pmatrix}0&1\\1&0\end{pmatrix}$ and $Z = \operatorname{diag}(1,-1)$.
--
--   Items 1–2 show that the support $a + L_\pi$ of a nonzero tensor in the class $P_N$ determines the even-block partition $\pi$, which is needed to track blocks through contractions (Lemma F.6.17). Item 3 is the edge condition $P^{\mathsf T}XP = 2Z \in \mathcal P$ in the $P$-transformability conclusion of Theorems F.6.16 and F.6.23.
--
--   **Formalization Note.** Vectors of $L_\pi$ are represented by unions of sub-collections $S \subseteq \pi$ (finsets of finsets), and inclusion of supports is `⊆`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, §F.6.5.1 ('L_π = span_{F2}{1_C : C ∈ π} ... For nonzero g, its support determines π: the inclusion-minimal nonzero vectors of L_π are precisely the block indicators') and Theorem F.6.16(3) ('P^T X P = 2Z ∈ P'), pp.F-39–F-40 (PDF pp.57–58).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_5_1_block_indicators
    {V : Type} [DecidableEq V] (π : Finset (Finset V))
    (hdisj : (π : Set (Finset V)).PairwiseDisjoint id) (hne : ∀ C ∈ π, C.Nonempty) :
    (∀ C ∈ π, ∀ S ⊆ π, S.Nonempty → S.biUnion id ⊆ C → S.biUnion id = C) ∧
    (∀ S ⊆ π, S.Nonempty →
      (∀ S' ⊆ π, S'.Nonempty → S'.biUnion id ⊆ S.biUnion id → S'.biUnion id = S.biUnion id) →
      ∃ C ∈ π, S.biUnion id = C) ∧
    (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℂ).transpose * !![0, 1; 1, 0] * !![1, 1; 1, -1] =
      (2 : ℂ) • !![1, 0; 0, -1] := by sorry

end FullHolant.Supplement

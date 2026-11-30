-- Prove2me | Theorems.hex_77.hex_53.Thm_IDPDilation_partition_one_row
-- name    : IDPDilation.partition_one_row
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:07:34.537742+00:00
-- url     : https://prove2.me/theorems/77535c4a-ea07-5621-8910-95089bab26c9
-- title:
--   Merging bounded pieces into equal groups: IDP of a positive row after a $K\cdot\mathrm{lcm}(1,\dots,K)$-dilation
-- statement:
--   Let $K\ge 1$ and put
--
--   $$M'=K\cdot\mathrm{lcm}(1,2,\dots,K).$$
--
--   Let $w_1,\dots,w_\ell$ be integers with $1\le w_j\le K$ (pieces of bounded size), and suppose that their total is a multiple of $M'$:
--
--   $$\sum_{j=1}^{\ell}w_j=k\,M'$$
--
--   for some $k\ge 0$. Then the pieces can be distributed into $k$ groups of equal total. That is, there is a map $g:\{1,\dots,\ell\}\to\{1,\dots,k\}$ such that for every group $l$
--
--   $$\sum_{j:\,g(j)=l}w_j=M'.$$
--
--   Equivalently, the one-row system $\{x\ge 0: a^\top x=M'b\}$ with integer entries $a_i\in[1,K]$ has the integer decomposition property. This is the one-row case of the IDP-after-dilation lemma, and it is the merging step in the proof that $n$-fold matrices have the IDP after a bounded dilation.
--
--   **Formalization Note** The pieces are indexed by `Fin ℓ` and the groups by `Fin k`, and $\mathrm{lcm}(1,\dots,K)$ is `(Finset.Icc 1 K).lcm id`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Lemma 8 in the case of a single row (d = 1) with entries in [1, K], as applied in the proof of Lemma 9 (p. 12: 'dilation factor M′ obtained from Lemma 8 for d = 1 and Δ = k'); explicit dilation factor M′ = K·lcm(1,…,K).

import Mathlib

namespace IDPDilation

theorem partition_one_row (K : ℕ) (hK : 1 ≤ K) (ℓ : ℕ) (w : Fin ℓ → ℕ)
    (hw : ∀ j, 1 ≤ w j ∧ w j ≤ K) (k : ℕ)
    (hsum : ∑ j, w j = k * (K * (Finset.Icc 1 K).lcm id)) :
    ∃ g : Fin ℓ → Fin k, ∀ l, ∑ j ∈ Finset.univ.filter (fun j => g j = l), w j =
      K * (Finset.Icc 1 K).lcm id := by sorry

end IDPDilation

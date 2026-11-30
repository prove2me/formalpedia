-- Prove2me | Theorems.hex_5d.hex_9d.Thm_FoundationsML_MultiClass_ecoc_complete_code_distance
-- name    : FoundationsML.MultiClass.ecoc_complete_code_distance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:44:37.964321+00:00
-- url     : https://prove2.me/theorems/5d9d4931-ec13-5994-a5cd-4f7a8dd02de9
-- title:
--   Complete code: $2^{k-1}-1$ columns, row distance $2^{k-2}$
-- statement:
--   This is the row-distance computation for the *complete code* in Allwein, Schapire and Singer (2000), Section 6.
--
--   Let $k\ge2$. The complete code has one column for each non-trivial partition of the label set $\{1,\dots,k\}$ into two nonempty parts, so it has $\ell=2^{k-1}-1$ columns. In the column of a partition $\{A,A^{\mathrm c}\}$, the entry of label $r$ is $M(r,A)=+1$ if $r\in A$ and $M(r,A)=-1$ otherwise.
--
--   We encode a column by the indicator vector $c\in\{\mathrm{true},\mathrm{false}\}^k$ of the part $A$ containing the first label, normalized by $c(1)=\mathrm{true}$. The partition is non-trivial exactly when $c$ also takes the value $\mathrm{false}$.
--
--   **Statement.**
--   1. The number of columns is $\ell=2^{k-1}-1$.
--   2. For any two distinct labels $r\ne r'$, the Hamming distance between rows $r$ and $r'$ is
--   $$\Delta(M(r),M(r'))=\sum_{\text{columns }c}\frac{1-M(r,c)M(r',c)}{2}=2^{k-2}=\frac{\ell+1}{2}.$$
--
--   Hence the minimum row distance of the complete code is $\rho=2^{k-2}$. This is exponentially larger than the distance $\rho=2$ of the one-against-all code, and it is the quantity that enters the training-error bounds of Theorem 1 and Corollary 2.
--
--   **Formalization Note.** Labels are elements of `Fin k`, and the first label is index $0$. Columns are the Boolean vectors `c : Fin k → Bool` with `c 0 = true` and some `c i = false`. The $\pm1$ entry is `if c r then 1 else -1`.
-- source:
--   Allwein, Schapire, Singer 2000, Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1:113-141, https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, Section 6, pp. 133-134 (complete code of size k x (2^{k-1}-1); 'the distance between each pair of rows is rho = (l+1)/2 = 2^{k-2}')

import Mathlib

namespace FoundationsML.MultiClass

theorem ecoc_complete_code_distance (k : ℕ) (hk : 2 ≤ k) (r r' : Fin k) (hrr : r ≠ r') :
    ((Finset.univ : Finset (Fin k → Bool)).filter
        (fun c => c ⟨0, by omega⟩ = true ∧ ∃ i, c i = false)).card = 2 ^ (k - 1) - 1 ∧
    ∑ c ∈ (Finset.univ : Finset (Fin k → Bool)).filter
        (fun c => c ⟨0, by omega⟩ = true ∧ ∃ i, c i = false),
      (1 - (if c r then (1 : ℝ) else -1) * (if c r' then (1 : ℝ) else -1)) / 2 =
      (2 : ℝ) ^ (k - 2) := by sorry

end FoundationsML.MultiClass

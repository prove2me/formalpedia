-- Prove2me | Theorems.hex_d9.hex_2c.Thm_LefebvreVariations_ekr_r_intersecting_equality_star
-- name    : LefebvreVariations.ekr_r_intersecting_equality_star
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:50:50.018952+00:00
-- url     : https://prove2.me/theorems/d92c0c23-5c6b-4089-bef2-d34cc36a79f8
-- title:
--   Lefebvre's variations, No. 348 — on a theme by Erdős, Ko and Rado: a maximum-size r-intersecting family of k-subsets of an n-set is a full r-star for large n
-- statement:
--   Fix integers $1\le r\le k$. There is $n_0$ such that for every $n>n_0$ the following holds: if $\mathcal F$ is a family of $k$-element subsets of $\{1,\dots,n\}$ any two of which share at least $r$ elements, and $|\mathcal F|=\binom{n-r}{k-r}$, then there is an $r$-element set $R\subseteq\{1,\dots,n\}$ such that
--   $$
--   \mathcal F=\Bigl\{A\subseteq\{1,\dots,n\}:\ |A|=k,\ R\subseteq A\Bigr\}.
--   $$
--
--   In words, for large $n$ the only $r$-intersecting families of $k$-sets of maximum possible size are the full $r$-stars. This is the uniqueness part of the $r$-intersecting Erdős–Ko–Rado theorem, known for $n>(r+1)(k-r+1)$ (Wilson). The size bound $|\mathcal F|\le\binom{n-r}{k-r}$ is not part of this statement; it is only used as a hypothesis here, in the form of equality.
--
--   **Formalization Note** Families are `Finset (Finset (Fin n))` contained in `powersetCard k univ`, with `r ≤ #(A ∩ B)` for all members. The cardinality hypothesis is `#𝓕 = (n - r).choose (k - r)` and the conclusion is the existence of `R` with `#R = r` and `𝓕` equal to the filter of `powersetCard k univ` by `R ⊆ A`. The threshold `n₀` is existentially quantified and may depend on `k` and `r`.
--
--   **Why this is a variation.** This varies LinearPathTuran.Exact.ekr_r_intersecting on the platform, an open theorem with a bound and a uniqueness clause. It keeps only the equality case, a family of exactly C(n-r,k-r) r-intersecting k-sets is an r-star for large n; the parent's separate bound |F| <= C(n-r,k-r) is dropped (here it appears only as an equality hypothesis), so this is the uniqueness half. The uniqueness for n > (r+1)(k-r+1) (Wilson 1984) was read on Wikipedia and the parent's source sentence in Furedi-Jiang-Seiver.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   R. M. Wilson, The exact bound in the Erdos-Ko-Rado theorem, Combinatorica 4 (1984), 247-257, for the full range n >= (r+1)(k-r+1) (bound) and n > (r+1)(k-r+1) (uniqueness); P. Frankl (1978) for large r; Erdos, Ko and Rado, Quart. J. Math. Oxford 12 (1961), 313-320 (case r=1 and large n). All cited from memory, page numbers not checked. Parent: Furedi, Jiang and Seiver, arXiv:1108.1247, Section 5, as quoted in the platform's parent statement.

import Mathlib

namespace LefebvreVariations

open Finset

/-- Uniqueness half of the `r`-intersecting Erdős–Ko–Rado theorem for large `n`: an `r`-intersecting
family of `k`-subsets of `[n]` with exactly `C(n - r, k - r)` members is the family of all `k`-sets
through a fixed `r`-set. The size bound itself is not stated here. -/
theorem ekr_r_intersecting_equality_star (k r : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k) :
    ∃ n₀ : ℕ, ∀ n > n₀, ∀ 𝓕 : Finset (Finset (Fin n)),
      𝓕 ⊆ (univ : Finset (Fin n)).powersetCard k →
      (∀ A ∈ 𝓕, ∀ B ∈ 𝓕, r ≤ #(A ∩ B)) →
      #𝓕 = (n - r).choose (k - r) →
        ∃ R : Finset (Fin n), #R = r ∧
          𝓕 = ((univ : Finset (Fin n)).powersetCard k).filter (fun A => R ⊆ A) := by
  sorry

end LefebvreVariations

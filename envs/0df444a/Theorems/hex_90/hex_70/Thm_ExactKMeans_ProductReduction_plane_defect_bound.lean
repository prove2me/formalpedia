-- Prove2me | Theorems.hex_90.hex_70.Thm_ExactKMeans_ProductReduction_plane_defect_bound
-- name    : ExactKMeans.ProductReduction.plane_defect_bound
-- status  : Proved
-- author  : @milia
-- created : 2026-11-28T23:28:36.920128+00:00
-- url     : https://prove2.me/theorems/90702bd9-969b-505f-a791-7df5803feac1
-- title:
--   Per-plane defect bound for selector two-clusterings (Lemma 15, combinatorial core)
-- statement:
--   This is the combinatorial core of the optimal-partition analysis of one selector (Lemma 15 of Section 5). It concerns one coordinate plane, on which a selector places $L=t-1$ arc points $u_0,\dots,u_{L-1}$ and their negatives $-u_0,\dots,-u_{L-1}$.
--
--   Fix integers $0\le s\le L$ and two $0/1$ patterns $P,R$ on $\{0,\dots,L-1\}$. Think of $P_l=1$ as "$u_l$ lies in the cluster" and $R_l=1$ as "$-u_l$ lies in the cluster". The prefix pattern of state $s$ is $P_l=[l<s]$, $R_l=[l\ge s]$. Put
--
--   $$
--   \sigma_l=\begin{cases}+1,& l<s\\ -1,& l\ge s\end{cases},\qquad
--   \varepsilon_l=P_l-R_l-\sigma_l,\qquad
--   w_l=|2s-2l-1|,
--   $$
--
--   $$
--   E=2\sum_{l<L}|\varepsilon_l|\,w_l-\Big(\sum_{l<L}\varepsilon_l\Big)^2,
--   \qquad
--   k=\sum_{l<L}\big(P_l+R_l-1\big).
--   $$
--
--   Here $\varepsilon_l$ records how the pattern deviates from the prefix pattern of $s$. The odd weight $w_l$ is the distance, in units of $\alpha$, of the $l$-th arc point from the bisector of the two state-$s$ centers. The integer $E$ is the leading term of the cost increase in this plane, and $k$ is the deviation of the cluster size from its balanced value.
--
--   **Claim.**
--   1. $k^2\le E$.
--   2. If $s=\#\{l<L: P_l=1\}$ and $E=0$, then $(P,R)$ is exactly the prefix pattern of $s$: for all $l<L$, $P_l=1\iff l<s$ and $R_l=1\iff s\le l$.
--
--   **Formalization Note.** Patterns are functions $\mathbb N\to\mathrm{Bool}$; only the values at $l<L$ matter. The weight is written by cases: $w_l=2s-2l-1$ for $l<s$ and $w_l=2l-2s+1$ otherwise. All quantities are integers.
-- source:
--   Bai, Fomin, Xu (2026), Exact Euclidean k-Means: Faster in the Plane, Hard Beyond It, held STOC 2027 submission; SHA-256 89f18334320ba73627305c6f8870ae70fef423ca012f8b71a3052e407c7e62ec, Lemma 15, printed p. 32 (PDF 33): combinatorial step of the optimal two-center analysis

import Mathlib

open scoped BigOperators Classical
open Finset

namespace ExactKMeans.ProductReduction

theorem plane_defect_bound (L s : ℕ) (hs : s ≤ L) (P R : ℕ → Bool) :
    let bz : Bool → ℤ := fun x => if x then 1 else 0
    let eps : ℕ → ℤ := fun l => bz (P l) - bz (R l) - (if l < s then 1 else -1)
    let wt : ℕ → ℤ := fun l =>
      if l < s then 2 * (s : ℤ) - 2 * l - 1 else 2 * (l : ℤ) - 2 * s + 1
    let E : ℤ := 2 * ∑ l ∈ range L, |eps l| * wt l - (∑ l ∈ range L, eps l) ^ 2
    (∑ l ∈ range L, (bz (P l) + bz (R l) - 1)) ^ 2 ≤ E ∧
      (((range L).filter (fun l => P l = true)).card = s → E = 0 →
        ∀ l < L, (P l = true ↔ l < s) ∧ (R l = true ↔ s ≤ l)) := by sorry

end ExactKMeans.ProductReduction

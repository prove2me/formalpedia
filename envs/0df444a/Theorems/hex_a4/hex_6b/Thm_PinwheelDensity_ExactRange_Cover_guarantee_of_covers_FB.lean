-- Prove2me | Theorems.hex_a4.hex_6b.Thm_PinwheelDensity_ExactRange_Cover_guarantee_of_covers_FB
-- name    : PinwheelDensity.ExactRange.Cover.guarantee_of_covers_FB
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:18:51.017254+00:00
-- url     : https://prove2.me/theorems/a46b871c-b6ff-5629-9535-6da1e9b31a1e
-- title:
--   Guarantee $S(m,B)$ from density covers, the second-entry fold domain and the balanced domain
-- statement:
--   Let $m\ge1$, $B=B_n/B_d>0$, and $N\ge2$ with $2Bm\le N$. Assume:
--
--   1. For every dimension $1\le n\le N$, the density domain is covered: every sorted vector $d_1\ge\dots\ge d_n>0$ with all $d_i\le 1/m$ and $\sum d_i\le B$ has RatSchedulable reciprocals $(1/d_i)$.
--   2. The *second-entry fold domain* is covered: every sorted $L\in(0,1/m]^N$ with
--   $$
--   \sum_{i=1}^{N-1}L_i\le B\qquad\text{and}\qquad\sum_{i=1}^{N}L_i\le B+\tfrac12 L_2
--   $$
--   has RatSchedulable reciprocals.
--   3. The *balanced potential domain* is covered: every sorted $d\in(0,1/m]^{N+1}$ with
--   $$
--   \sum_{i=1}^{N}d_i\le B\qquad\text{and}\qquad d_1<2\,d_N
--   $$
--   has RatSchedulable reciprocals.
--
--   Then the guarantee $S(m,B)$ holds: every list of integer periods, all at least $m$, with density at most $B$ is schedulable.
--
--   This refines the folding argument of resource 885 (Lemmas 12–13). Instances are folded down to dimension $N+1$ while keeping potential at most $B$. A potential vector of dimension $N+1$ is either balanced, and is then covered directly, or satisfies $d_1\ge 2d_N$. In the second case, folding the two smallest tasks into one task of density $2d_N$ gives a vector with at least two entries $\ge 2d_N$, so its second-largest entry is at least the folded density. This is what makes the method work for $(m,B)=(5,13/15)$, where the plain fold domain (with $L_1$ in place of $L_2$) contains unschedulable real vectors.
--
--   **Formalization Note** $L_2$ is `L.getD 1 0`, $d_1$ is `d.headD 0`, and $d_N$ is `d.getD (N - 1) 0`.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 5, Lemmas 11–13 and Appendix A (proof of Lemma 12), equation (1); Arisan (paper 387), Lemma A.4 (pair fold), Lemma A.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

theorem guarantee_of_covers_FB (m Bn Bd N : ℕ) (hm : 1 ≤ m) (hBd : 0 < Bd) (hN : 2 ≤ N)
    (hBm : 2 * Bn * m ≤ N * Bd)
    (hD : ∀ n, 1 ≤ n → n ≤ N → Covered RatSchedulable ⟨n, Bn, Bd, false⟩ (fullR n 1 m))
    (hF : ∀ L : List ℚ, L.length = N → L.Pairwise (· ≥ ·) → (∀ x ∈ L, 0 < x ∧ x ≤ 1 / (m : ℚ)) →
      (L.take (N - 1)).sum ≤ (Bn : ℚ) / Bd → L.sum ≤ (Bn : ℚ) / Bd + L.getD 1 0 / 2 →
      RatSchedulable (L.map fun x => 1 / x))
    (hB : ∀ d : List ℚ, d.length = N + 1 → d.Pairwise (· ≥ ·) → (∀ x ∈ d, 0 < x ∧ x ≤ 1 / (m : ℚ)) →
      (d.take N).sum ≤ (Bn : ℚ) / Bd → d.headD 0 < 2 * d.getD (N - 1) 0 →
      RatSchedulable (d.map fun x => 1 / x)) :
    Guarantee m ((Bn : ℚ) / Bd) := by sorry

end PinwheelDensity.ExactRange.Cover

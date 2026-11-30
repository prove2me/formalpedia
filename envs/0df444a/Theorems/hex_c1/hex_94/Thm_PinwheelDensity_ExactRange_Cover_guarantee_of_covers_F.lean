-- Prove2me | Theorems.hex_c1.hex_94.Thm_PinwheelDensity_ExactRange_Cover_guarantee_of_covers_F
-- name    : PinwheelDensity.ExactRange.Cover.guarantee_of_covers_F
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:42:26.019615+00:00
-- url     : https://prove2.me/theorems/c1942209-6d52-47f0-bd96-999dff575df5
-- title:
--   Guarantee $S(m,B)$ from density covers and the half-maximum fold domain
-- statement:
--   Let $m\ge1$, $B=B_n/B_d>0$, and $N\ge2$ with $2Bm\le N$. Assume:
--
--   1. For every dimension $1\le n\le N$, the density domain is covered: every sorted vector $d_1\ge\dots\ge d_n>0$ with all $d_i\le 1/m$ and $\sum d_i\le B$ has RatSchedulable reciprocals $(1/d_i)$.
--   2. The *nine-task fold domain* (for general $N$) is covered: every sorted $L\in(0,1/m]^N$ with
--   $$
--   \sum_{i=1}^{N-1}L_i\le B\qquad\text{and}\qquad\sum_{i=1}^{N}L_i\le B+\tfrac12 L_1
--   $$
--   has RatSchedulable reciprocals.
--
--   Then the guarantee $S(m,B)$ holds: every list of integer periods, all at least $m$, with density at most $B$ is schedulable.
--
--   This refines the folding argument of resource 885 (Lemmas 12–13). Instances of dimension greater than $N$ are folded down to dimension $N+1$ while keeping potential at most $B$. One further fold of the two smallest tasks gives a vector of dimension $N$ with potential at most $B$ and density at most $B$ plus half of the folded density, hence at most $B+L_1/2$. The extra half-maximum constraint excludes unschedulable real vectors of the plain potential domain. This makes the method work for $(m,B)=(5,13/15)$, where the plain nine-task potential domain contains unschedulable real vectors.
--
--   **Formalization Note** $L_1$ is `L.headD 0`; the dimension-$N$ hypothesis is stated directly on lists rather than through `Covered`.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 5, Lemmas 11–13 and Appendix A (proof of Lemma 12), equation (1); Arisan (paper 387), Lemma A.4 (pair fold), Lemma A.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

theorem guarantee_of_covers_F (m Bn Bd N : ℕ) (hm : 1 ≤ m) (hBd : 0 < Bd) (hN : 2 ≤ N)
    (hBm : 2 * Bn * m ≤ N * Bd)
    (hD : ∀ n, 1 ≤ n → n ≤ N → Covered RatSchedulable ⟨n, Bn, Bd, false⟩ (fullR n 1 m))
    (hF : ∀ L : List ℚ, L.length = N → L.Pairwise (· ≥ ·) → (∀ x ∈ L, 0 < x ∧ x ≤ 1 / (m : ℚ)) →
      (L.take (N - 1)).sum ≤ (Bn : ℚ) / Bd → L.sum ≤ (Bn : ℚ) / Bd + L.headD 0 / 2 →
      RatSchedulable (L.map fun x => 1 / x)) :
    Guarantee m ((Bn : ℚ) / Bd) := by sorry

end PinwheelDensity.ExactRange.Cover

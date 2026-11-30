-- Prove2me | Theorems.hex_9e.hex_f2.Thm_PinwheelDensity_ExactRange_Cover_guarantee_of_covers
-- name    : PinwheelDensity.ExactRange.Cover.guarantee_of_covers
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:44:31.938348+00:00
-- url     : https://prove2.me/theorems/9ef23f3b-885b-4866-a1e7-75cfe240c1e2
-- title:
--   Guarantee $S(m,B)$ from covered density and potential domains
-- statement:
--   Let $m\ge1$, $B=B_n/B_d>0$ and $N\ge2$ with $2Bm\le N$. Suppose that
--
--   1. for every dimension $1\le n<N$, every density vector $d$ with $1/m\ge d_1\ge\dots\ge d_n>0$ and $\sum_i d_i\le B$ has a schedulable period vector $(1/d_i)$, and
--   2. every vector $d$ with $1/m\ge d_1\ge\dots\ge d_N>0$ and potential $\sum_{i<N} d_i\le B$ has a schedulable period vector.
--
--   Then the guarantee $S(m,B)$ holds: every finite list of integer periods $a_i\ge m$ with $\sum_i 1/a_i\le B$ is schedulable.
--
--   The proof sorts the densities and uses Lemma A.1 of the source to pass between integer and rational schedulability. Instances of dimension below $N$ are handled by the first hypothesis. Larger instances are folded: the two smallest densities $y\ge z$ are replaced by one task of density $2y$ (Lemma A.4, unfolding). The condition $2Bm\le N$ keeps $2y\le 1/m$. Folding does not increase the potential, so the instance reaches dimension $N$ with potential at most $B$, where the second hypothesis applies.
--
--   This is the dimension-reduction argument of Fujiwara–Gutowski–Ouchi–Wolff (Lemma 7, with the minimum-period variant of Lemma 13), stated for an arbitrary minimum period.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff 2026, A Simple Computer-Assisted Proof of the 5/6-Bound for Real-Period Pinwheel Scheduling, Section 2 Lemma 7 (eq. (1)) and Section 5 Lemma 13; Arisan, mission paper 387, Lemma A.1 and Lemma A.4

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

theorem guarantee_of_covers (m Bn Bd N : ℕ) (hm : 1 ≤ m) (hBd : 0 < Bd) (hN : 2 ≤ N)
    (hBm : 2 * Bn * m ≤ N * Bd)
    (hD : ∀ n, 1 ≤ n → n < N → Covered RatSchedulable ⟨n, Bn, Bd, false⟩ (fullR n 1 m))
    (hP : Covered RatSchedulable ⟨N, Bn, Bd, true⟩ (fullR N 1 m)) :
    Guarantee m ((Bn : ℚ) / Bd) := by sorry

end PinwheelDensity.ExactRange.Cover

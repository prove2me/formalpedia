-- Prove2me | Theorems.hex_72.hex_b1.Thm_MindUploadReproducibility_paired_spread_bounds
-- name    : MindUploadReproducibility.paired_spread_bounds
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T18:38:35.03603+00:00
-- url     : https://prove2.me/theorems/72b14ef9-18be-5b65-9734-179d619a17fd
-- title:
--   Sharp variance bounds when a replication loses the pairing of fixed scores
-- statement:
--   Two implementations of a prespecified paired benchmark each return one scalar score per unit. Suppose the two score multisets are retained but the matching of their unit identifiers is lost. Assume no constraints on the possible one-to-one matchings. Sort each multiset in increasing order, writing $a_i,b_i$ for the resulting lists, and let $\pi$ permute the second list. For $n\ge1$, the mean of the paired differences $a_i-b_{\pi(i)}$ is independent of $\pi$; denote it by $m$.
--
--   Show that the exact minimum of the variance of the paired differences is attained by matching equal ranks and the exact maximum is attained by matching opposite ranks. In the formal result this is expressed for the sum $\sum_i(a_i-b_{\pi(i)}-m)^2$ at any common center $m$, so dividing by $n$ and choosing the common mean gives the variance. The same bounds apply to an unbiased sample variance after division by $n-1$ when $n>1$.
--
--   The result gives a sensitivity check for lost correspondence, not a way to choose or replace the authentic pairing. Matching means alone cannot show that a variance-based reproducibility check will agree. The result does not establish coverage of any particular confidence interval.
-- source:
--   mind-upload.com Research guide, Six experiments built from the literature, item 6 (R11–R12), which requires preserving cell matches and checking prespecified equivalence tolerances: https://mind-upload.com/action.html . The theorem is a synthetic audit certificate for finite scores and uses the rearrangement inequality for attaining the extrema; it is not biological evidence.

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace MindUploadReproducibility

theorem paired_spread_bounds
    (n : ℕ) (a b : Fin n → ℝ) (ha : Monotone a) (hb : Monotone b)
    (m : ℝ) (σ : Equiv.Perm (Fin n)) :
    (∑ i, (a i - b (σ i))) = (∑ i, (a i - b i)) ∧
    (∑ i, (a i - b i - m)^2) ≤ (∑ i, (a i - b (σ i) - m)^2) ∧
    (∑ i, (a i - b (σ i) - m)^2) ≤ (∑ i, (a i - b (Fin.revPerm i) - m)^2) := by sorry
end MindUploadReproducibility

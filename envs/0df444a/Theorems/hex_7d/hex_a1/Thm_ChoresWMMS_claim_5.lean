-- Prove2me | Theorems.hex_7d.hex_a1.Thm_ChoresWMMS_claim_5
-- name    : ChoresWMMS.claim_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:04.744329+00:00
-- url     : https://prove2.me/theorems/7da18612-fb1f-50db-843d-910f7c24c734
-- title:
--   Claim 5 — social cost before the first unallocated item is below 3(W₁+⋯+W_p)
-- statement:
--   Inside the proof by contradiction of Lemma 1: on a canonical instance, if $e_h$ is the first unallocated item of a run of Algorithm 1 and $p$ is the largest group index with $L_p\le h-1$, then $sc^{h-1}(N)<3W_1+\dots+3W_p$.
--
--   Differences from the source:
--   - reading: Claim stated inside the proof by contradiction of Lemma 1 (e_h the first unallocated item, p the largest group index with L_p ≤ h − 1) → these are explicit hypotheses IsFirstUnallocated own h and IsLastGroupBefore I h p; reason: proof-internal claim carries its context (trap 25); by Theorem 3 these hypotheses never hold, as the paper's proof by contradiction implies
--   - encoding: the allocation computed by Algorithm 1 (remaining ties broken arbitrarily) → every run own satisfying IsAlgorithm1Run (all tie-breaks); an item whose N_h is empty stays unallocated (own e = none); reason: arbitrary tie-breaks are universally quantified; the paper proves N_h is never empty, so the convention only fixes a case the paper excludes
--   - encoding: groups G_1..G_k of equal-weight agents, w_1 > ⋯ > w_k, n_i, W_i, L_r (1-based) → groupOf, groupWeight, groupSize, groupTotal and threshold computed from the distinct weights (1-based groups); item e_h is e : Fin m with h = e.val + 1; reason: same objects on canonical instances
-- source:
--   arXiv:2510.06581v2, Claim 5, p. 10

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

/-- Claim 5 (arXiv:2510.06581v2, p. 10), inside the proof by contradiction of Lemma 1: if `e_h` is
the first unallocated item of a run of Algorithm 1 on a canonical instance and `p` is the largest
group index with `L_p ≤ h − 1`, then `sc^{h−1}(N) < 3W_1 + ⋯ + 3W_p`. -/
theorem claim_5 {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own)
    (h p : ℕ) (hh : IsFirstUnallocated own h) (hp : IsLastGroupBefore I h p) :
    socialCost I own (h - 1) univ < 3 * ∑ s ∈ Icc 1 p, groupTotal I s := by sorry

end ChoresWMMS

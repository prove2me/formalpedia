-- Prove2me | Theorems.hex_c2.hex_ba.Thm_ChoresWMMS_claim_3
-- name    : ChoresWMMS.claim_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:09.205023+00:00
-- url     : https://prove2.me/theorems/c2ba0086-042f-5031-a2ae-ac199f077a69
-- title:
--   Claim 3 — items in overlapping life windows cost the later delegate twice as much
-- statement:
--   On a canonical instance, for every run of Algorithm 1 and every choice of last-to-exit agents $a_r$: for groups $i_1<i_2$, if an item $e_h\in\Phi_{i_1}\cap\Phi_{i_2}$ is allocated to $a_{i_1}$, then $v_{i_2}(e_h)\ge 2v_{i_1}(e_h)$.
--
--   Differences from the source:
--   - encoding: the allocation computed by Algorithm 1 (remaining ties broken arbitrarily) → every run own satisfying IsAlgorithm1Run (all tie-breaks); an item whose N_h is empty stays unallocated (own e = none); reason: arbitrary tie-breaks are universally quantified; the paper proves N_h is never empty, so the convention only fixes a case the paper excludes
--   - reading: a_i is 'the' agent of G_i who becomes inactive last; d_i = argmax_h {v_i(e_h) > w_i}; f_i the round a_i becomes inactive → any choice del of a last-to-exit agent per group (IsLastToExit); d_i = 0 if no item costs a_i more than w_i; f_i = m if a_i never becomes inactive; reason: ties among agents are not resolved by the paper, so every choice is covered; d_i = 0 is consistent with d_i ≤ L_i and L_1 = 0; the paper is silent on agents that never exit, and m keeps Φ_i inside [1, m]
--   - encoding: groups G_1..G_k of equal-weight agents, w_1 > ⋯ > w_k, n_i, W_i, L_r (1-based) → groupOf, groupWeight, groupSize, groupTotal and threshold computed from the distinct weights (1-based groups); item e_h is e : Fin m with h = e.val + 1; reason: same objects on canonical instances
-- source:
--   arXiv:2510.06581v2, Claim 3, p. 10

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

/-- Claim 3 (arXiv:2510.06581v2, p. 10): for groups `i₁ < i₂` with delegates `a_{i₁}`, `a_{i₂}`,
an item of `Φ_{i₁} ∩ Φ_{i₂}` allocated to `a_{i₁}` costs `a_{i₂}` at least twice as much:
`v_{i₂}(e_h) ≥ 2 v_{i₁}(e_h)`. -/
theorem claim_3 {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own)
    (del : ℕ → Fin n) (hdel : IsLastToExit I own del)
    (i₁ i₂ : ℕ) (h1 : 1 ≤ i₁) (h12 : i₁ < i₂) (h2 : i₂ ≤ numGroups I)
    (e : Fin m) (he₁ : e ∈ lifeWindow I own del i₁) (he₂ : e ∈ lifeWindow I own del i₂)
    (hown : own e = some (del i₁)) :
    2 * I.v (del i₁) e ≤ I.v (del i₂) e := by sorry

end ChoresWMMS

-- Prove2me | Theorems.hex_8b.hex_f2.Thm_ChoresWMMS_claim_7
-- name    : ChoresWMMS.claim_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:11.73318+00:00
-- url     : https://prove2.me/theorems/8bf2e50a-24b9-5262-acf7-6c0b29c8c021
-- title:
--   Claim 7 — capped proxy cost of [1, L_{r₂}] is below 3(W₁+⋯+W_{r₂−1})
-- statement:
--   In a canonical instance, for groups $1\le r_1<r_2\le k$: $v^*_{r_1}([1,L_{r_2}])\le v^*_{r_1}([1,L_{r_2}])_{w_{r_2}}<3W_1+\dots+3W_{r_2-1}$.
--
--   Differences from the source:
--   - generalization: r_1, r_2 the first two delegating groups of N* → any groups 1 ≤ r_1 < r_2 ≤ k; reason: the bound involves only v*_{r_1}, L_{r_2}, w_{r_2} and the W_j, not the run; the delegating pair is a special case
--   - encoding: [1, L_{r_2}] with L_{r_2} an integer; v* defined for every index h → indices 1..⌊L_{r_2}⌋₊ summed over ℕ (not truncated at m); reason: L_r is an integer on canonical instances and v* is a function of the index alone, as printed
--   - encoding: groups G_1..G_k of equal-weight agents, w_1 > ⋯ > w_k, n_i, W_i, L_r (1-based) → groupOf, groupWeight, groupSize, groupTotal and threshold computed from the distinct weights (1-based groups); item e_h is e : Fin m with h = e.val + 1; reason: same objects on canonical instances
-- source:
--   arXiv:2510.06581v2, Claim 7, p. 13

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

/-- Claim 7 (arXiv:2510.06581v2, p. 13): for groups `r₁ < r₂` (in the paper the first two
delegating groups), `v*_{r₁}([1, L_{r₂}]) ≤ v*_{r₁}([1, L_{r₂}])_{w_{r₂}} < 3W_1 + ⋯ + 3W_{r₂−1}`.
-/
theorem claim_7 {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (r₁ r₂ : ℕ) (h1 : 1 ≤ r₁) (h12 : r₁ < r₂) (h2 : r₂ ≤ numGroups I) :
    proxySum I r₁ 1 ⌊threshold I r₂⌋₊ ≤
        cappedProxySum I r₁ 1 ⌊threshold I r₂⌋₊ (groupWeight I r₂) ∧
      cappedProxySum I r₁ 1 ⌊threshold I r₂⌋₊ (groupWeight I r₂) <
        3 * ∑ s ∈ Ico 1 r₂, groupTotal I s := by sorry

end ChoresWMMS

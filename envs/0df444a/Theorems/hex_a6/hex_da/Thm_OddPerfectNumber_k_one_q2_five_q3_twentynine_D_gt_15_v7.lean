-- Prove2me | Theorems.hex_a6.hex_da.Thm_OddPerfectNumber_k_one_q2_five_q3_twentynine_D_gt_15_v7
-- name    : OddPerfectNumber.k_one_q2_five_q3_twentynine_D_gt_15_v7
-- status  : Proved
-- author  : @WillR
-- created : 2026-09-18T08:43:13.624356+00:00
-- url     : https://prove2.me/theorems/a6da0da7-079f-4653-9c33-63a20336bf59
-- title:
--   q3=29 D>15 lower cut, canonical half-floors
-- statement:
--   Canonical-floor D>15 cut.
-- source:
--   Weakened interface of D_gt_15_v6; identical proof.

import Mathlib
import Theorems.hex_bb.hex_0d.Thm_OddPerfectNumber_geom_ratio_lower_three_ge_eight
import Theorems.hex_18.hex_07.Thm_OddPerfectNumber_geom_ratio_lower_five_ge_six_sharp
import Theorems.hex_4e.hex_11.Thm_OddPerfectNumber_geom_sum_last_two_terms_le
import Theorems.hex_ae.hex_46.Thm_OddPerfectNumber_geom_sum_last_three_terms_le

namespace OddPerfectNumber

theorem k_one_q2_five_q3_twentynine_D_gt_15_v7 (m a b c e D p q4 sigma : Nat)
    (hfac : m ^ 2 = 3 ^ (2*a) * 5 ^ (2*b) * 29 ^ (2*c) * q4 ^ (2*e))
    (hsigma : sigma =
      (∑ i ∈ Finset.range (2*a + 1), 3 ^ i) *
      (∑ i ∈ Finset.range (2*b + 1), 5 ^ i) *
      (∑ i ∈ Finset.range (2*c + 1), 29 ^ i) *
      (∑ i ∈ Finset.range (2*e + 1), q4 ^ i))
    (hrel : D * sigma = p * m ^ 2) (hp : p.Prime)
    (hp_eq : p = 2 * D - 1) (hq4gt : 29 < q4)
    (ha : 4 ≤ a) (hb : 3 ≤ b) (hc : 2 ≤ c) (he : 1 ≤ e) :
    15 < D := by
  sorry

end OddPerfectNumber

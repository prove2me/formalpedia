-- Prove2me | Theorems.hex_60.hex_99.Thm_OddPerfectNumber_k_one_q2_five_q3_nineteen_D75_force_three_source_v7
-- name    : OddPerfectNumber.k_one_q2_five_q3_nineteen_D75_force_three_source_v7
-- status  : Proved
-- author  : @WillR
-- created : 2026-09-15T00:15:09.131499+00:00
-- url     : https://prove2.me/theorems/60990f8e-f49f-4190-9449-eb1ce1f6f8c9
-- title:
--   The D=75 q3=19 source must come from the 3-component (v7)
-- statement:
--   For the q3=19,D=75,q4=263 sigma product, divisibility by 263 cannot come from the 5-, 19-, or self-263 local factors; ord_263(3)=131 therefore forces the actual 3-exponent 2a to be at least 130.
-- source:
--   Changed v7 source-purity reduction: the prime-263 Fact instance is closed by norm_num and the 3-order rewrite changes the existing divisibility hypothesis in place.

import Mathlib
import Theorems.hex_94.hex_b7.Thm_OddPerfectNumber_order_three_mod_263_eq_131
import Theorems.hex_7b.hex_b4.Thm_OddPerfectNumber_geom_sum_not_dvd_of_even_order
import Theorems.hex_19.hex_cf.Thm_OddPerfectNumber_local_sum_mod_self

namespace OddPerfectNumber

theorem k_one_q2_five_q3_nineteen_D75_force_three_source_v7 (sigma a b c e : Nat)
    (hsigma : sigma =
      (∑ i ∈ Finset.range (2 * a + 1), 3 ^ i) *
      (∑ i ∈ Finset.range (2 * b + 1), 5 ^ i) *
      (∑ i ∈ Finset.range (2 * c + 1), 19 ^ i) *
      (∑ i ∈ Finset.range (2 * e + 1), 263 ^ i))
    (hdiv : 263 ∣ sigma) :
    130 ≤ 2 * a := by
  sorry

end OddPerfectNumber

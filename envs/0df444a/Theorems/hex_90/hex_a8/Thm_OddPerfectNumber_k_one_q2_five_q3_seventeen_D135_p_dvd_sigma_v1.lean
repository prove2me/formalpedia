-- Prove2me | Theorems.hex_90.hex_a8.Thm_OddPerfectNumber_k_one_q2_five_q3_seventeen_D135_p_dvd_sigma_v1
-- name    : OddPerfectNumber.k_one_q2_five_q3_seventeen_D135_p_dvd_sigma_v1
-- status  : Proved
-- author  : @WillR
-- created : 2026-09-18T14:39:29.330904+00:00
-- url     : https://prove2.me/theorems/90a83d4d-af7d-40fd-bb89-950297b299b5
-- title:
--   q17 D135 Euler prime divides sigma
-- statement:
--   From D=135, p=2D-1 prime and D*sigma=p*m^2, the Euler prime divides sigma since it is coprime to D.

import Mathlib

namespace OddPerfectNumber

theorem k_one_q2_five_q3_seventeen_D135_p_dvd_sigma_v1 (m D p sigma : Nat)
    (hrel : D * sigma = p * m ^ 2)
    (hp_eq : p = 2 * D - 1) (hp : p.Prime)
    (hD : D = 135) :
    p ∣ sigma := by
  sorry

end OddPerfectNumber

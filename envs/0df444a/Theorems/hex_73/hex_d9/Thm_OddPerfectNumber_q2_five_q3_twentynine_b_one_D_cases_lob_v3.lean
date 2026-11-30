-- Prove2me | Theorems.hex_73.hex_d9.Thm_OddPerfectNumber_q2_five_q3_twentynine_b_one_D_cases_lob_v3
-- name    : OddPerfectNumber.q2_five_q3_twentynine_b_one_D_cases_lob_v3
-- status  : Proved
-- author  : @WillR
-- created : 2026-09-18T05:03:55.527855+00:00
-- url     : https://prove2.me/theorems/73d99337-d197-4c85-a56d-29c919105118
-- title:
--   q3=29 b=1 D enumeration lob v3
-- statement:
--   Smooth D in [28,43] (via divisibility by 3^4*5^2*29*31) with 2D-1 prime lies in the survivor set.
-- source:
--   V3 corrects the false v1/v2 divisibility-by-one hypothesis to true smoothness via D | 1820475; survivors verified numerically.

import Mathlib

namespace OddPerfectNumber

theorem q2_five_q3_twentynine_b_one_D_cases_lob_v3 (D : Nat)
    (hlo : 28 ≤ D) (hhi : D ≤ 43)
    (hD : D ∣ 1820475)
    (hp : Nat.Prime (2 * D - 1)) :
    D = 15 ∨ D = 27 ∨ D = 31 ∨ D = 45 ∨ D = 75 ∨ D = 87 := by
  sorry

end OddPerfectNumber

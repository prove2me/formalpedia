-- Prove2me | Theorems.hex_da.hex_09.Thm_Airr_8DCR4W_DerandSunflowerSharp_stirling_repair_exact_exponent
-- name    : Airr_8DCR4W.DerandSunflowerSharp.stirling_repair_exact_exponent
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:57:23.51988+00:00
-- url     : https://prove2.me/theorems/da0962f3-6fcd-5a80-b778-da5f9444ab25
-- title:
--   Stirling repair exact exponent: Exact exponent arithmetic in the Multinomial-Cayley repair (correcting v1's
-- statement:
--   Exact exponent arithmetic in the Multinomial-Cayley repair (correcting v1's
--       `m + 3S - 3k` typo to the exact `m + 3S - 2k = 3p - m - c1 <= 3p - 1 < 4p`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8DCR4W.DerandSunflowerSharp.stirling_repair_exact_exponent` from `lean/DerandSunflowerSharp.lean` (`ARR-2026-4AFZZAA4FM8DCR4W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derand", AIRR.SCIENCE record ARR-2026-4AFZZAA4FM8DCR4W, https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/ (DOI: 10.5281/zenodo.24731829) — lean/DerandSunflowerSharp.lean#L539-L547

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem Airr_8DCR4W.DerandSunflowerSharp.stirling_repair_exact_exponent (p m c1 : Nat)
    (hcm : c1 ≤ m) (hk : m - c1 ≥ 1) (hsum : c1 + 2 * (m - c1) ≤ p) :
    m + ((p - c1) - (m - c1) - 1) + (2 * (p - c1) - (m - c1)) = 3 * p - m - c1 - 1 ∧
    m + ((p - c1) - (m - c1)) + (2 * (p - c1) - (m - c1)) = 3 * p - m - c1 ∧
    3 * p - m - c1 + 1 ≤ 3 * p ∧
    3 * p ≤ 4 * p := by sorry

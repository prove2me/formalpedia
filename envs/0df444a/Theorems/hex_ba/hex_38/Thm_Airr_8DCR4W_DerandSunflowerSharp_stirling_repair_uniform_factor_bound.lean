-- Prove2me | Theorems.hex_ba.hex_38.Thm_Airr_8DCR4W_DerandSunflowerSharp_stirling_repair_uniform_factor_bound
-- name    : Airr_8DCR4W.DerandSunflowerSharp.stirling_repair_uniform_factor_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:58:49.655656+00:00
-- url     : https://prove2.me/theorems/ba385bef-7ea4-5e5a-ab34-934ec5586fdf
-- title:
--   Stirling repair uniform factor bound: Full cleared-denominator uniform Multinomial-Cayley repair factor bound for all `p, m, c1`
-- statement:
--   Full cleared-denominator uniform Multinomial-Cayley repair factor bound for all `p, m, c1`
--       with `k = m - c1 >= 1` and `c1 + 2*k <= p`:
--       `binom m c1 * binom (S - k - 1) (k - 1) * 4^S * fact p
--          <= 2^k * (2^(3*p - m - c1) * fact m * p^(p - m))`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8DCR4W.DerandSunflowerSharp.stirling_repair_uniform_factor_bound` from `lean/DerandSunflowerSharp.lean` (`ARR-2026-4AFZZAA4FM8DCR4W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derand", AIRR.SCIENCE record ARR-2026-4AFZZAA4FM8DCR4W, https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/ (DOI: 10.5281/zenodo.24731829) — lean/DerandSunflowerSharp.lean#L549-L595

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem Airr_8DCR4W.DerandSunflowerSharp.stirling_repair_uniform_factor_bound (p m c1 : Nat)
    (hcm : c1 ≤ m) (hk : m - c1 ≥ 1) (hsum : c1 + 2 * (m - c1) ≤ p) :
    let k := m - c1
    let S := p - c1
    binom m c1 * binom (S - k - 1) (k - 1) * 4 ^ S * fact p ≤
      2 ^ k * (2 ^ (3 * p - m - c1) * fact m * p ^ (p - m)) := by sorry

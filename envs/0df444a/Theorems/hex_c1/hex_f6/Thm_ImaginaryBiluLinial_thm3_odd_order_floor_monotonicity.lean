-- Prove2me | Theorems.hex_c1.hex_f6.Thm_ImaginaryBiluLinial_thm3_odd_order_floor_monotonicity
-- name    : ImaginaryBiluLinial.thm3_odd_order_floor_monotonicity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T18:24:43.049326+00:00
-- url     : https://prove2.me/theorems/c1f63832-c90d-542c-8f07-1a982fb1bf51
-- title:
--   Thm3 odd order floor monotonicity: Theorem 3 (Integer Monotonicity Step of the Odd-Order Spectral-Radius Floor)
-- statement:
--   Theorem 3 (Integer Monotonicity Step of the Odd-Order Spectral-Radius Floor).
--     For integers `r, q, d, M` with `q <= r` and `(2*r + 1) * d <= 2 * q * M^2`,
--     we have `(2*r + 1) * d <= 2 * r * M^2` (since `M^2 >= 0`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImaginaryBiluLinial.thm3_odd_order_floor_monotonicity` from `src/lean/ImaginaryBiluLinialCore.lean` (`ARR-2026-6Y8RXZETTK8HTT8B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Parity-Refined Spectral-Radius Floors, Four-Class Mod-4 Duality Between {+-1} and {+-i} Connections, and the Complex Rescue of Bilu-Linial", AIRR.SCIENCE record ARR-2026-6Y8RXZETTK8HTT8B, https://airr.science/papers/ARR-2026-6Y8RXZETTK8HTT8B/ (DOI: 10.5281/zenodo.24731769) â€” src/lean/ImaginaryBiluLinialCore.lean#L80-L98

import Definitions.hex_84.hex_ee.Def_ImaginaryBiluLinialCore_8HTT8B

open ImaginaryBiluLinial ImaginaryBiluLinial.ZGauss ImaginaryBiluLinial.SkewAlg

theorem ImaginaryBiluLinial.thm3_odd_order_floor_monotonicity (r q d M : Int)
    (hqr : q ≤ r) (hbound : (2 * r + 1) * d ≤ 2 * q * (M * M)) :
    (2 * r + 1) * d ≤ 2 * r * (M * M) := by sorry

-- Prove2me | Theorems.hex_af.hex_8d.Thm_Airr_8DCR4W_DerandSunflowerSharp_binom_le_two_pow
-- name    : Airr_8DCR4W.DerandSunflowerSharp.binom_le_two_pow
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:57:14.893665+00:00
-- url     : https://prove2.me/theorems/af8d32b5-12cb-5918-8397-ac279bb04e89
-- title:
--   Binom le two pow (ARR-2026-4AFZZAA4FM8DCR4W)
-- statement:
--   Formalized theorem `Airr_8DCR4W.DerandSunflowerSharp.binom_le_two_pow` from **Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derandomized Sunflowers** (`ARR-2026-4AFZZAA4FM8DCR4W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DerandSunflowerSharp.lean` (`ARR-2026-4AFZZAA4FM8DCR4W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derand", AIRR.SCIENCE record ARR-2026-4AFZZAA4FM8DCR4W, https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/ (DOI: 10.5281/zenodo.24731829) — lean/DerandSunflowerSharp.lean#L450-L462

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem Airr_8DCR4W.DerandSunflowerSharp.binom_le_two_pow : ∀ n k : Nat, binom n k ≤ 2 ^ n := by sorry

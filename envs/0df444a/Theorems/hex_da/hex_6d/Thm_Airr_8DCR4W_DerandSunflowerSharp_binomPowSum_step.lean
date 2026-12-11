-- Prove2me | Theorems.hex_da.hex_6d.Thm_Airr_8DCR4W_DerandSunflowerSharp_binomPowSum_step
-- name    : Airr_8DCR4W.DerandSunflowerSharp.binomPowSum_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:00:01.79218+00:00
-- url     : https://prove2.me/theorems/da6d9fec-13b4-5de8-9570-1792f8deb856
-- title:
--   Binom Pow Sum step (ARR-2026-4AFZZAA4FM8DCR4W)
-- statement:
--   Formalized theorem `Airr_8DCR4W.DerandSunflowerSharp.binomPowSum_step` from **Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derandomized Sunflowers** (`ARR-2026-4AFZZAA4FM8DCR4W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DerandSunflowerSharp.lean` (`ARR-2026-4AFZZAA4FM8DCR4W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derand", AIRR.SCIENCE record ARR-2026-4AFZZAA4FM8DCR4W, https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/ (DOI: 10.5281/zenodo.24731829) — lean/DerandSunflowerSharp.lean#L1113-L1167

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem Airr_8DCR4W.DerandSunflowerSharp.binomPowSum_step (n x y : Nat) :
    ∀ k : Nat, k ≤ n →
      binomPowSum (n + 1) x y (k + 1) =
      y * binomPowSum n x y (k + 1) + x * binomPowSum n x y k := by sorry

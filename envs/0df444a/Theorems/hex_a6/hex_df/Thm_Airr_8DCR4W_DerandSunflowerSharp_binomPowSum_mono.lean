-- Prove2me | Theorems.hex_a6.hex_df.Thm_Airr_8DCR4W_DerandSunflowerSharp_binomPowSum_mono
-- name    : Airr_8DCR4W.DerandSunflowerSharp.binomPowSum_mono
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:58:38.219152+00:00
-- url     : https://prove2.me/theorems/a6df9f6d-1c59-56e1-8e8f-ed0e6158f145
-- title:
--   Binom Pow Sum mono (ARR-2026-4AFZZAA4FM8DCR4W)
-- statement:
--   Formalized theorem `Airr_8DCR4W.DerandSunflowerSharp.binomPowSum_mono` from **Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derandomized Sunflowers** (`ARR-2026-4AFZZAA4FM8DCR4W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DerandSunflowerSharp.lean` (`ARR-2026-4AFZZAA4FM8DCR4W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derand", AIRR.SCIENCE record ARR-2026-4AFZZAA4FM8DCR4W, https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/ (DOI: 10.5281/zenodo.24731829) — lean/DerandSunflowerSharp.lean#L1184-L1197

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem Airr_8DCR4W.DerandSunflowerSharp.binomPowSum_mono (n x y : Nat) :
    ∀ k m : Nat, k ≤ m → binomPowSum n x y k ≤ binomPowSum n x y m := by sorry

-- Prove2me | Theorems.hex_7d.hex_12.Thm_Airr_8DCR4W_DerandSunflowerSharp_muSum_mul_const
-- name    : Airr_8DCR4W.DerandSunflowerSharp.muSum_mul_const
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:57:51.907311+00:00
-- url     : https://prove2.me/theorems/7d123cde-7328-55c1-b0f8-480163364c55
-- title:
--   Mu Sum mul const (ARR-2026-4AFZZAA4FM8DCR4W)
-- statement:
--   Formalized theorem `Airr_8DCR4W.DerandSunflowerSharp.muSum_mul_const` from **Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derandomized Sunflowers** (`ARR-2026-4AFZZAA4FM8DCR4W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DerandSunflowerSharp.lean` (`ARR-2026-4AFZZAA4FM8DCR4W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derand", AIRR.SCIENCE record ARR-2026-4AFZZAA4FM8DCR4W, https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/ (DOI: 10.5281/zenodo.24731829) — lean/DerandSunflowerSharp.lean#L678-L686

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem Airr_8DCR4W.DerandSunflowerSharp.muSum_mul_const (a b c : Int) :
    ∀ (m : Nat) (f : List Bool → Int),
      muSum a b m (fun xs => c * f xs) = c * muSum a b m f := by sorry

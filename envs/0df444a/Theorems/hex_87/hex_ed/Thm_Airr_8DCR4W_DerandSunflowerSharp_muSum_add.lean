-- Prove2me | Theorems.hex_87.hex_ed.Thm_Airr_8DCR4W_DerandSunflowerSharp_muSum_add
-- name    : Airr_8DCR4W.DerandSunflowerSharp.muSum_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:57:42.717066+00:00
-- url     : https://prove2.me/theorems/87eddef2-b9fc-540b-803c-dd3bee0402a6
-- title:
--   Mu Sum add (ARR-2026-4AFZZAA4FM8DCR4W)
-- statement:
--   Formalized theorem `Airr_8DCR4W.DerandSunflowerSharp.muSum_add` from **Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derandomized Sunflowers** (`ARR-2026-4AFZZAA4FM8DCR4W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DerandSunflowerSharp.lean` (`ARR-2026-4AFZZAA4FM8DCR4W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derand", AIRR.SCIENCE record ARR-2026-4AFZZAA4FM8DCR4W, https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/ (DOI: 10.5281/zenodo.24731829) — lean/DerandSunflowerSharp.lean#L667-L676

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem Airr_8DCR4W.DerandSunflowerSharp.muSum_add (a b : Int) :
    ∀ (m : Nat) (f g : List Bool → Int),
      muSum a b m (fun xs => f xs + g xs) = muSum a b m f + muSum a b m g := by sorry

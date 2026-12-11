-- Prove2me | Theorems.hex_be.hex_bc.Thm_Airr_8DCR4W_DerandSunflowerSharp_eKraw_zero_left
-- name    : Airr_8DCR4W.DerandSunflowerSharp.eKraw_zero_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:58:17.75259+00:00
-- url     : https://prove2.me/theorems/bebcbce4-7ae0-59af-9158-5cef30132f51
-- title:
--   E Kraw zero left (ARR-2026-4AFZZAA4FM8DCR4W)
-- statement:
--   Formalized theorem `Airr_8DCR4W.DerandSunflowerSharp.eKraw_zero_left` from **Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derandomized Sunflowers** (`ARR-2026-4AFZZAA4FM8DCR4W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DerandSunflowerSharp.lean` (`ARR-2026-4AFZZAA4FM8DCR4W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derand", AIRR.SCIENCE record ARR-2026-4AFZZAA4FM8DCR4W, https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/ (DOI: 10.5281/zenodo.24731829) — lean/DerandSunflowerSharp.lean#L712-L714

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem Airr_8DCR4W.DerandSunflowerSharp.eKraw_zero_left (a b : Int) : ∀ l : List Bool, eKraw a b 0 l = 1 := by sorry

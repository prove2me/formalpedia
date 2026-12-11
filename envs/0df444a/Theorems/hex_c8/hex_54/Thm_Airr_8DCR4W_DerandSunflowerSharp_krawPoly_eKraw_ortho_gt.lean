-- Prove2me | Theorems.hex_c8.hex_54.Thm_Airr_8DCR4W_DerandSunflowerSharp_krawPoly_eKraw_ortho_gt
-- name    : Airr_8DCR4W.DerandSunflowerSharp.krawPoly_eKraw_ortho_gt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:59:55.616009+00:00
-- url     : https://prove2.me/theorems/c854f24f-0cef-50c3-922a-6e39b56aacaf
-- title:
--   Kraw Poly e Kraw ortho gt (ARR-2026-4AFZZAA4FM8DCR4W)
-- statement:
--   Formalized theorem `Airr_8DCR4W.DerandSunflowerSharp.krawPoly_eKraw_ortho_gt` from **Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derandomized Sunflowers** (`ARR-2026-4AFZZAA4FM8DCR4W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DerandSunflowerSharp.lean` (`ARR-2026-4AFZZAA4FM8DCR4W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derand", AIRR.SCIENCE record ARR-2026-4AFZZAA4FM8DCR4W, https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/ (DOI: 10.5281/zenodo.24731829) — lean/DerandSunflowerSharp.lean#L942-L962

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem Airr_8DCR4W.DerandSunflowerSharp.krawPoly_eKraw_ortho_gt (a b : Int) (m : Nat) :
    ∀ (k j : Nat), k < j →
      muSum a b m (fun xs => krawPoly a b k xs * eKraw a b j xs) = 0 := by sorry

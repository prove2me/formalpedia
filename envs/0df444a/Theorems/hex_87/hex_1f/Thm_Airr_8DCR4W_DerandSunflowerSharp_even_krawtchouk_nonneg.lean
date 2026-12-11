-- Prove2me | Theorems.hex_87.hex_1f.Thm_Airr_8DCR4W_DerandSunflowerSharp_even_krawtchouk_nonneg
-- name    : Airr_8DCR4W.DerandSunflowerSharp.even_krawtchouk_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:59:26.208738+00:00
-- url     : https://prove2.me/theorems/871fa93e-da64-5553-87f6-ec2a653a6339
-- title:
--   Even krawtchouk nonneg: Universal nonnegativity of the even-`2k` Krawtchouk dual-LP polynomial
-- statement:
--   Universal nonnegativity of the even-`2k` Krawtchouk dual-LP polynomial.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8DCR4W.DerandSunflowerSharp.even_krawtchouk_nonneg` from `lean/DerandSunflowerSharp.lean` (`ARR-2026-4AFZZAA4FM8DCR4W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derand", AIRR.SCIENCE record ARR-2026-4AFZZAA4FM8DCR4W, https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/ (DOI: 10.5281/zenodo.24731829) — lean/DerandSunflowerSharp.lean#L1054-L1057

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem Airr_8DCR4W.DerandSunflowerSharp.even_krawtchouk_nonneg (a b : Int) (k : Nat) (xs : List Bool) :
    0 ≤ krawPoly a b k xs * krawPoly a b k xs := by sorry

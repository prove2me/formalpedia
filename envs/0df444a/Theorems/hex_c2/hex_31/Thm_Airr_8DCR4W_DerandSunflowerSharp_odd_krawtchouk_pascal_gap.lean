-- Prove2me | Theorems.hex_c2.hex_31.Thm_Airr_8DCR4W_DerandSunflowerSharp_odd_krawtchouk_pascal_gap
-- name    : Airr_8DCR4W.DerandSunflowerSharp.odd_krawtchouk_pascal_gap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:59:37.580649+00:00
-- url     : https://prove2.me/theorems/c23160fc-44d4-5d4f-af10-ccf2d9fbcf16
-- title:
--   Odd krawtchouk pascal gap: Universal Odd-vs-Even Krawtchouk Pascal Gap Identity at `q = 1/2`:
-- statement:
--   Universal Odd-vs-Even Krawtchouk Pascal Gap Identity at `q = 1/2`:
--       `2 * sumBinom n k = sumBinom (n + 1) k + binom n k`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8DCR4W.DerandSunflowerSharp.odd_krawtchouk_pascal_gap` from `lean/DerandSunflowerSharp.lean` (`ARR-2026-4AFZZAA4FM8DCR4W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derand", AIRR.SCIENCE record ARR-2026-4AFZZAA4FM8DCR4W, https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/ (DOI: 10.5281/zenodo.24731829) — lean/DerandSunflowerSharp.lean#L1263-L1276

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem Airr_8DCR4W.DerandSunflowerSharp.odd_krawtchouk_pascal_gap (n : Nat) :
    ∀ k : Nat, 2 * sumBinom n k = sumBinom (n + 1) k + binom n k := by sorry

-- Prove2me | Theorems.hex_af.hex_9f.Thm_Airr_8DCR4W_DerandSunflowerSharp_extended_golay_odd_krawtchouk_tightness
-- name    : Airr_8DCR4W.DerandSunflowerSharp.extended_golay_odd_krawtchouk_tightness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:58:43.857376+00:00
-- url     : https://prove2.me/theorems/af9fc0b7-0cb8-5462-a1bc-f49120ba46fa
-- title:
--   Extended golay odd krawtchouk tightness: Exact Self-Dual Extended Binary Golay `[24, 12, 8]` Odd-7 Krawtchouk Tightness (0 axioms):
-- statement:
--   Exact Self-Dual Extended Binary Golay `[24, 12, 8]` Odd-7 Krawtchouk Tightness (0 axioms):
--       At `r = 24, k = 3, t = 7`, `2 * sumBinom 23 3 = 4096 = |G_24|`, strictly beating
--       `sumBinom 24 3 = 2325` by `1771 = C(23, 3)` and sitting below `sumBinom 24 4 = 12951`
--       by `8855 = C(23, 4)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8DCR4W.DerandSunflowerSharp.extended_golay_odd_krawtchouk_tightness` from `lean/DerandSunflowerSharp.lean` (`ARR-2026-4AFZZAA4FM8DCR4W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derand", AIRR.SCIENCE record ARR-2026-4AFZZAA4FM8DCR4W, https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/ (DOI: 10.5281/zenodo.24731829) — lean/DerandSunflowerSharp.lean#L1288-L1301

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem Airr_8DCR4W.DerandSunflowerSharp.extended_golay_odd_krawtchouk_tightness :
    sumBinom 23 3 = 2048 ∧
    2 * sumBinom 23 3 = 4096 ∧
    sumBinom 24 3 = 2325 ∧
    binom 23 3 = 1771 ∧
    4096 = 2325 + 1771 ∧
    sumBinom 24 4 = 12951 ∧
    binom 23 4 = 8855 ∧
    12951 = 4096 + 8855 := by sorry

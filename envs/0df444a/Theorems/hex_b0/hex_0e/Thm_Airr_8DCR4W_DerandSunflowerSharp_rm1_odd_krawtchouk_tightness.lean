-- Prove2me | Theorems.hex_b0.hex_0e.Thm_Airr_8DCR4W_DerandSunflowerSharp_rm1_odd_krawtchouk_tightness
-- name    : Airr_8DCR4W.DerandSunflowerSharp.rm1_odd_krawtchouk_tightness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:00:32.327856+00:00
-- url     : https://prove2.me/theorems/b00e051c-cda9-5bc5-b43e-3952c47e403e
-- title:
--   Rm1 odd krawtchouk tightness: Exact Reed-Muller `RM(1, m)` Odd-3 Krawtchouk tightness (`r = 2^m`, `t = 3`, `q = 1/2`):
-- statement:
--   Exact Reed-Muller `RM(1, m)` Odd-3 Krawtchouk tightness (`r = 2^m`, `t = 3`, `q = 1/2`):
--       `2 * sumBinom (2^m - 1) 1 = 2^(m + 1) = |RM(1, m)|`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8DCR4W.DerandSunflowerSharp.rm1_odd_krawtchouk_tightness` from `lean/DerandSunflowerSharp.lean` (`ARR-2026-4AFZZAA4FM8DCR4W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derand", AIRR.SCIENCE record ARR-2026-4AFZZAA4FM8DCR4W, https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/ (DOI: 10.5281/zenodo.24731829) — lean/DerandSunflowerSharp.lean#L1257-L1261

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem Airr_8DCR4W.DerandSunflowerSharp.rm1_odd_krawtchouk_tightness (m : Nat) :
    2 * sumBinom (2 ^ m - 1) 1 = 2 ^ (m + 1) := by sorry

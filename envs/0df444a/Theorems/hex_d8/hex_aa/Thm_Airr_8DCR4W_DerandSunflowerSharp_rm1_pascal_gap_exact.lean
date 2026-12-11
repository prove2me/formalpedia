-- Prove2me | Theorems.hex_d8.hex_aa.Thm_Airr_8DCR4W_DerandSunflowerSharp_rm1_pascal_gap_exact
-- name    : Airr_8DCR4W.DerandSunflowerSharp.rm1_pascal_gap_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:00:13.308354+00:00
-- url     : https://prove2.me/theorems/d8aac310-1807-533c-8987-124d12ad02b3
-- title:
--   Rm1 pascal gap exact: Exact `RM(1, m)` Pascal gap (`+(2^m - 1) = C(2^m - 1, 1)` over even `t = 2` for all `m : Nat`)
-- statement:
--   Exact `RM(1, m)` Pascal gap (`+(2^m - 1) = C(2^m - 1, 1)` over even `t = 2` for all `m : Nat`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8DCR4W.DerandSunflowerSharp.rm1_pascal_gap_exact` from `lean/DerandSunflowerSharp.lean` (`ARR-2026-4AFZZAA4FM8DCR4W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derand", AIRR.SCIENCE record ARR-2026-4AFZZAA4FM8DCR4W, https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/ (DOI: 10.5281/zenodo.24731829) — lean/DerandSunflowerSharp.lean#L1278-L1286

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem Airr_8DCR4W.DerandSunflowerSharp.rm1_pascal_gap_exact (m : Nat) :
    2 * sumBinom (2 ^ m - 1) 1 = sumBinom (2 ^ m) 1 + (2 ^ m - 1) ∧
    binom (2 ^ m - 1) 1 = 2 ^ m - 1 := by sorry

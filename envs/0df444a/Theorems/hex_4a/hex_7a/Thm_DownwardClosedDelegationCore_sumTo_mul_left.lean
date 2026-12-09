-- Prove2me | Theorems.hex_4a.hex_7a.Thm_DownwardClosedDelegationCore_sumTo_mul_left
-- name    : DownwardClosedDelegationCore.sumTo_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:56:22.080595+00:00
-- url     : https://prove2.me/theorems/4a7a743c-eeba-5e92-9089-a484f5d7dbb0
-- title:
--   Sum To mul left (ARR-2026-33WRPE9H2N84PR9Q)
-- statement:
--   Formalized theorem `DownwardClosedDelegationCore.sumTo_mul_left` from **Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds** (`ARR-2026-33WRPE9H2N84PR9Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DownwardClosedDelegationCore.lean` (`ARR-2026-33WRPE9H2N84PR9Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds", AIRR.SCIENCE record ARR-2026-33WRPE9H2N84PR9Q, https://airr.science/papers/ARR-2026-33WRPE9H2N84PR9Q/ (DOI: 10.5281/zenodo.24645622) â€” lean/DownwardClosedDelegationCore.lean#L41-L45

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem DownwardClosedDelegationCore.sumTo_mul_left (d : Nat) (c : Int) (f : Nat → Int) :
    sumTo d (fun k => c * f k) = c * sumTo d f := by sorry

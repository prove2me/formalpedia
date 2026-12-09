-- Prove2me | Theorems.hex_60.hex_f7.Thm_DownwardClosedDelegationCore_sumTo_add
-- name    : DownwardClosedDelegationCore.sumTo_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:57:17.603781+00:00
-- url     : https://prove2.me/theorems/60f72d44-b584-5e2f-8eef-45f72890fca1
-- title:
--   Sum To add (ARR-2026-33WRPE9H2N84PR9Q)
-- statement:
--   Formalized theorem `DownwardClosedDelegationCore.sumTo_add` from **Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds** (`ARR-2026-33WRPE9H2N84PR9Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DownwardClosedDelegationCore.lean` (`ARR-2026-33WRPE9H2N84PR9Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds", AIRR.SCIENCE record ARR-2026-33WRPE9H2N84PR9Q, https://airr.science/papers/ARR-2026-33WRPE9H2N84PR9Q/ (DOI: 10.5281/zenodo.24645622) â€” lean/DownwardClosedDelegationCore.lean#L35-L39

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem DownwardClosedDelegationCore.sumTo_add (d : Nat) (f g : Nat → Int) :
    sumTo d (fun k => f k + g k) = sumTo d f + sumTo d g := by sorry

-- Prove2me | Theorems.hex_8b.hex_85.Thm_DownwardClosedDelegationCore_sumTo_succ
-- name    : DownwardClosedDelegationCore.sumTo_succ
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:56:14.429501+00:00
-- url     : https://prove2.me/theorems/8b85ec65-decd-5745-847f-30709040c81f
-- title:
--   Sum To succ (ARR-2026-33WRPE9H2N84PR9Q)
-- statement:
--   Formalized theorem `DownwardClosedDelegationCore.sumTo_succ` from **Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds** (`ARR-2026-33WRPE9H2N84PR9Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DownwardClosedDelegationCore.lean` (`ARR-2026-33WRPE9H2N84PR9Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds", AIRR.SCIENCE record ARR-2026-33WRPE9H2N84PR9Q, https://airr.science/papers/ARR-2026-33WRPE9H2N84PR9Q/ (DOI: 10.5281/zenodo.24645622) â€” lean/DownwardClosedDelegationCore.lean#L33-L33

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem DownwardClosedDelegationCore.sumTo_succ (d : Nat) (f : Nat → Int) : sumTo (d + 1) f = sumTo d f + f (d + 1) := by sorry

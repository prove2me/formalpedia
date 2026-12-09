-- Prove2me | Theorems.hex_49.hex_fa.Thm_DownwardClosedDelegationCore_ipow_succ
-- name    : DownwardClosedDelegationCore.ipow_succ
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:56:05.597251+00:00
-- url     : https://prove2.me/theorems/49fa7873-c054-533b-89ab-7d4657a164aa
-- title:
--   Ipow succ (ARR-2026-33WRPE9H2N84PR9Q)
-- statement:
--   Formalized theorem `DownwardClosedDelegationCore.ipow_succ` from **Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds** (`ARR-2026-33WRPE9H2N84PR9Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DownwardClosedDelegationCore.lean` (`ARR-2026-33WRPE9H2N84PR9Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds", AIRR.SCIENCE record ARR-2026-33WRPE9H2N84PR9Q, https://airr.science/papers/ARR-2026-33WRPE9H2N84PR9Q/ (DOI: 10.5281/zenodo.24645622) â€” lean/DownwardClosedDelegationCore.lean#L32-L32

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem DownwardClosedDelegationCore.ipow_succ (x : Int) (n : Nat) : ipow x (n + 1) = x * ipow x n := by sorry

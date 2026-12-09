-- Prove2me | Theorems.hex_84.hex_64.Thm_DownwardClosedDelegationCore_binom_gt_zero
-- name    : DownwardClosedDelegationCore.binom_gt_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:56:42.687813+00:00
-- url     : https://prove2.me/theorems/84640275-e934-55c6-9781-eef25d958ab0
-- title:
--   Binom gt zero (ARR-2026-33WRPE9H2N84PR9Q)
-- statement:
--   Formalized theorem `DownwardClosedDelegationCore.binom_gt_zero` from **Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds** (`ARR-2026-33WRPE9H2N84PR9Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DownwardClosedDelegationCore.lean` (`ARR-2026-33WRPE9H2N84PR9Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds", AIRR.SCIENCE record ARR-2026-33WRPE9H2N84PR9Q, https://airr.science/papers/ARR-2026-33WRPE9H2N84PR9Q/ (DOI: 10.5281/zenodo.24645622) â€” lean/DownwardClosedDelegationCore.lean#L56-L67

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem DownwardClosedDelegationCore.binom_gt_zero (n k : Nat) (h : n < k) : binom n k = 0 := by sorry

-- Prove2me | Theorems.hex_74.hex_e9.Thm_DownwardClosedDelegationCore_sumFin_le
-- name    : DownwardClosedDelegationCore.sumFin_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:57:05.912193+00:00
-- url     : https://prove2.me/theorems/74e9eafb-ad1e-5e1a-8e31-9a972da7f61c
-- title:
--   Sum Fin le (ARR-2026-33WRPE9H2N84PR9Q)
-- statement:
--   Formalized theorem `DownwardClosedDelegationCore.sumFin_le` from **Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds** (`ARR-2026-33WRPE9H2N84PR9Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DownwardClosedDelegationCore.lean` (`ARR-2026-33WRPE9H2N84PR9Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds", AIRR.SCIENCE record ARR-2026-33WRPE9H2N84PR9Q, https://airr.science/papers/ARR-2026-33WRPE9H2N84PR9Q/ (DOI: 10.5281/zenodo.24645622) â€” lean/DownwardClosedDelegationCore.lean#L206-L213

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem DownwardClosedDelegationCore.sumFin_le {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) : sumFin f ≤ sumFin g := by sorry

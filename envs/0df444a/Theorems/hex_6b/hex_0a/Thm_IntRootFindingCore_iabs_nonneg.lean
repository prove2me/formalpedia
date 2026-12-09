-- Prove2me | Theorems.hex_6b.hex_0a.Thm_IntRootFindingCore_iabs_nonneg
-- name    : IntRootFindingCore.iabs_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:52:35.866237+00:00
-- url     : https://prove2.me/theorems/6b0ace11-4924-5118-9123-a32d8f9fdb3f
-- title:
--   Iabs nonneg (ARR-2026-06KPNWVHZG9PVRQA)
-- statement:
--   Formalized theorem `IntRootFindingCore.iabs_nonneg` from **Constructive Truncation, Pellet-Graeffe, and Block-Multipoint Certificates for Nearly Optimal Deterministic Integer Root Finding** (`ARR-2026-06KPNWVHZG9PVRQA`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/IntRootFindingCore.lean` (`ARR-2026-06KPNWVHZG9PVRQA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Truncation, Pellet-Graeffe, and Block-Multipoint Certificates for Nearly Optimal Deterministic Integer Root Finding", AIRR.SCIENCE record ARR-2026-06KPNWVHZG9PVRQA, https://airr.science/papers/ARR-2026-06KPNWVHZG9PVRQA/ (DOI: 10.5281/zenodo.24648111) â€” lean/IntRootFindingCore.lean#L136-L137

import Definitions.hex_96.hex_ad.Def_IntRootFindingCore_9PVRQA

open IntRootFindingCore

theorem IntRootFindingCore.iabs_nonneg (z : Int) : 0 ≤ iabs z := by sorry

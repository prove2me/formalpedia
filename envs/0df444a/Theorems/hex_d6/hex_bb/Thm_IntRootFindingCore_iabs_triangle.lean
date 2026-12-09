-- Prove2me | Theorems.hex_d6.hex_bb.Thm_IntRootFindingCore_iabs_triangle
-- name    : IntRootFindingCore.iabs_triangle
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:52:44.411002+00:00
-- url     : https://prove2.me/theorems/d6bbeac8-fb96-5aaf-ae54-4ea7e3547a36
-- title:
--   Iabs triangle (ARR-2026-06KPNWVHZG9PVRQA)
-- statement:
--   Formalized theorem `IntRootFindingCore.iabs_triangle` from **Constructive Truncation, Pellet-Graeffe, and Block-Multipoint Certificates for Nearly Optimal Deterministic Integer Root Finding** (`ARR-2026-06KPNWVHZG9PVRQA`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/IntRootFindingCore.lean` (`ARR-2026-06KPNWVHZG9PVRQA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Truncation, Pellet-Graeffe, and Block-Multipoint Certificates for Nearly Optimal Deterministic Integer Root Finding", AIRR.SCIENCE record ARR-2026-06KPNWVHZG9PVRQA, https://airr.science/papers/ARR-2026-06KPNWVHZG9PVRQA/ (DOI: 10.5281/zenodo.24648111) â€” lean/IntRootFindingCore.lean#L139-L140

import Definitions.hex_96.hex_ad.Def_IntRootFindingCore_9PVRQA

open IntRootFindingCore

theorem IntRootFindingCore.iabs_triangle (a b : Int) : iabs (a + b) ≤ iabs a + iabs b := by sorry

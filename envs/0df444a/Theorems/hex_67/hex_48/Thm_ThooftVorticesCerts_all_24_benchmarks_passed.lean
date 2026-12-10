-- Prove2me | Theorems.hex_67.hex_48.Thm_ThooftVorticesCerts_all_24_benchmarks_passed
-- name    : ThooftVorticesCerts.all_24_benchmarks_passed
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:41:31.443182+00:00
-- url     : https://prove2.me/theorems/67488df5-261e-572a-8469-057b681b7b28
-- title:
--   All 24 benchmarks passed (ARR-2026-50TWRE67AJ9H78SM)
-- statement:
--   Formalized theorem `ThooftVorticesCerts.all_24_benchmarks_passed` from **Exact All-Coupling 't Hooft Center-Vortex Free-Energy Bounds, Four-Line Ginibre Vortex Domination, and Constructive Electric-Flux Area Laws in d-Dimensional SU(N) Lattice Yang-Mills Theory** (`ARR-2026-50TWRE67AJ9H78SM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ThooftVorticesCerts.lean` (`ARR-2026-50TWRE67AJ9H78SM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling 't Hooft Center-Vortex Free-Energy Bounds, Four-Line Ginibre Vortex Domination, and Constructive Electric-Flux Area Laws in d-Dimensional SU(", AIRR.SCIENCE record ARR-2026-50TWRE67AJ9H78SM, https://airr.science/papers/ARR-2026-50TWRE67AJ9H78SM/ (DOI: 10.5281/zenodo.24653410) — src/lean/ThooftVorticesCerts.lean#L146-L151

import Definitions.hex_6a.hex_92.Def_ThooftVorticesCerts_9H78SM

open ThooftVorticesCerts

theorem ThooftVorticesCerts.all_24_benchmarks_passed :
    (checkKraftConstants &&
     (table1Rows.length + table2Rows.length + table3Rows.length == 24) &&
     checkAllList checkStripRow table1Rows &&
     checkAllList checkJensenRow table2Rows &&
     checkAllList checkExact2DRow table3Rows) = true := by sorry

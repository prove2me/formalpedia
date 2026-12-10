-- Prove2me | Theorems.hex_c9.hex_69.Thm_SinkhornTropicalCore_quadratic_monge_cross_ratio_exact
-- name    : SinkhornTropicalCore.quadratic_monge_cross_ratio_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:05:51.795632+00:00
-- url     : https://prove2.me/theorems/c96987f9-00ab-5b3c-af98-b085592134c6
-- title:
--   Quadratic monge cross ratio exact (ARR-2026-15YWB6H0GB91CR4Z)
-- statement:
--   Formalized theorem `SinkhornTropicalCore.quadratic_monge_cross_ratio_exact` from **Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport** (`ARR-2026-15YWB6H0GB91CR4Z`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SinkhornTropicalCore.lean` (`ARR-2026-15YWB6H0GB91CR4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport", AIRR.SCIENCE record ARR-2026-15YWB6H0GB91CR4Z, https://airr.science/papers/ARR-2026-15YWB6H0GB91CR4Z/ (DOI: 10.5281/zenodo.24641746) — src/lean/SinkhornTropicalCore.lean#L325-L342

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem SinkhornTropicalCore.quadratic_monge_cross_ratio_exact (i i' j j' : Int) :
    quadCost i j' + quadCost i' j - quadCost i j - quadCost i' j' =
    2 * (i' - i) * (j' - j) := by sorry

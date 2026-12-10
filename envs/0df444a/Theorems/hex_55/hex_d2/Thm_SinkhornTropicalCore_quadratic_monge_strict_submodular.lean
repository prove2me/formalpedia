-- Prove2me | Theorems.hex_55.hex_d2.Thm_SinkhornTropicalCore_quadratic_monge_strict_submodular
-- name    : SinkhornTropicalCore.quadratic_monge_strict_submodular
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:07:03.197685+00:00
-- url     : https://prove2.me/theorems/55d28bf1-2eaf-5d01-8b54-b9dc3717ad70
-- title:
--   Quadratic monge strict submodular (ARR-2026-15YWB6H0GB91CR4Z)
-- statement:
--   Formalized theorem `SinkhornTropicalCore.quadratic_monge_strict_submodular` from **Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport** (`ARR-2026-15YWB6H0GB91CR4Z`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SinkhornTropicalCore.lean` (`ARR-2026-15YWB6H0GB91CR4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport", AIRR.SCIENCE record ARR-2026-15YWB6H0GB91CR4Z, https://airr.science/papers/ARR-2026-15YWB6H0GB91CR4Z/ (DOI: 10.5281/zenodo.24641746) — src/lean/SinkhornTropicalCore.lean#L344-L350

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem SinkhornTropicalCore.quadratic_monge_strict_submodular (i i' j j' : Int) (hi : i < i') (hj : j < j') :
    0 < quadCost i j' + quadCost i' j - quadCost i j - quadCost i' j' := by sorry

-- Prove2me | Theorems.hex_48.hex_e0.Thm_SinkhornTropicalCore_getLast_cons_append_singleton
-- name    : SinkhornTropicalCore.getLast_cons_append_singleton
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:04:55.832678+00:00
-- url     : https://prove2.me/theorems/48e0d7ec-e47c-53bc-9da1-8e746f11489a
-- title:
--   Get Last cons append singleton (ARR-2026-15YWB6H0GB91CR4Z)
-- statement:
--   Formalized theorem `SinkhornTropicalCore.getLast_cons_append_singleton` from **Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport** (`ARR-2026-15YWB6H0GB91CR4Z`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SinkhornTropicalCore.lean` (`ARR-2026-15YWB6H0GB91CR4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport", AIRR.SCIENCE record ARR-2026-15YWB6H0GB91CR4Z, https://airr.science/papers/ARR-2026-15YWB6H0GB91CR4Z/ (DOI: 10.5281/zenodo.24641746) — src/lean/SinkhornTropicalCore.lean#L153-L156

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem SinkhornTropicalCore.getLast_cons_append_singleton {α : Type} :
    ∀ (mid : List α) (u v : α), (u :: (mid ++ [v])).getLast (by simp) = v := by sorry

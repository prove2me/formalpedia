-- Prove2me | Theorems.hex_c5.hex_97.Thm_AbelianRamsey_split_trailing_true
-- name    : AbelianRamsey.split_trailing_true
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:20:25.672719+00:00
-- url     : https://prove2.me/theorems/c5976649-2917-57ca-8206-9f980b46c792
-- title:
--   Split trailing true (ARR-2026-13X6JRZ7N49RGA7E)
-- statement:
--   Formalized theorem `AbelianRamsey.split_trailing_true` from **Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime Cubic Separation** (`ARR-2026-13X6JRZ7N49RGA7E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/AbelianRamseyCore.lean` (`ARR-2026-13X6JRZ7N49RGA7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime C", AIRR.SCIENCE record ARR-2026-13X6JRZ7N49RGA7E, https://airr.science/papers/ARR-2026-13X6JRZ7N49RGA7E/ (DOI: 10.5281/zenodo.24641744) — src/lean/AbelianRamseyCore.lean#L460-L467

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem AbelianRamsey.split_trailing_true (u : List Bool) (hmem : false ∈ u) :
    ∃ pre s, u = pre ++ [false] ++ List.replicate s true := by sorry

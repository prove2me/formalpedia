-- Prove2me | Theorems.hex_68.hex_cd.Thm_AbelianRamsey_listWt_append
-- name    : AbelianRamsey.listWt_append
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:17:39.712383+00:00
-- url     : https://prove2.me/theorems/68cd5835-88be-55d2-93eb-658291213e05
-- title:
--   List Wt append (ARR-2026-13X6JRZ7N49RGA7E)
-- statement:
--   Formalized theorem `AbelianRamsey.listWt_append` from **Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime Cubic Separation** (`ARR-2026-13X6JRZ7N49RGA7E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/AbelianRamseyCore.lean` (`ARR-2026-13X6JRZ7N49RGA7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime C", AIRR.SCIENCE record ARR-2026-13X6JRZ7N49RGA7E, https://airr.science/papers/ARR-2026-13X6JRZ7N49RGA7E/ (DOI: 10.5281/zenodo.24641744) — src/lean/AbelianRamseyCore.lean#L373-L386

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem AbelianRamsey.listWt_append (u v : List Bool) : listWt (u ++ v) = listWt u + listWt v := by sorry

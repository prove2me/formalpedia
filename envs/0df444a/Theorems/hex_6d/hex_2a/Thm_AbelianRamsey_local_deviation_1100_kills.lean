-- Prove2me | Theorems.hex_6d.hex_2a.Thm_AbelianRamsey_local_deviation_1100_kills
-- name    : AbelianRamsey.local_deviation_1100_kills
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:19:03.080911+00:00
-- url     : https://prove2.me/theorems/6d2ae700-690e-56d4-914b-28912ce14b0e
-- title:
--   Local deviation 1100 kills: **Theorem 5.1 (4-Case Local Deviation Obstruction on `(1100)^*`):**
-- statement:
--   **Theorem 5.1 (4-Case Local Deviation Obstruction on `(1100)^*`):**
--       Any deviation from `1, 1, 0, 0, ...` dies immediately or within 1 additional bit.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AbelianRamsey.local_deviation_1100_kills` from `src/lean/AbelianRamseyCore.lean` (`ARR-2026-13X6JRZ7N49RGA7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime C", AIRR.SCIENCE record ARR-2026-13X6JRZ7N49RGA7E, https://airr.science/papers/ARR-2026-13X6JRZ7N49RGA7E/ (DOI: 10.5281/zenodo.24641744) — src/lean/AbelianRamseyCore.lean#L980-L987

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem AbelianRamsey.local_deviation_1100_kills :
    hasAp3List [0, 0, 1, 1, 0, 1] = true ∧
    hasAp3List [1, 1, 0, 0, 1, 0] = true ∧
    (∀ b : Bool, hasAp3List [1, 1, 0, 0, 1, 1, 0, 0, 0, if b then 1 else 0] = true) ∧
    (∀ b : Bool, hasAp3List [0, 0, 1, 1, 0, 0, 1, 1, 1, if b then 1 else 0] = true) := by sorry

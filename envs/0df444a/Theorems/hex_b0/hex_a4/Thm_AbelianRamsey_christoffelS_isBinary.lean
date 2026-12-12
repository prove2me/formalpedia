-- Prove2me | Theorems.hex_b0.hex_a4.Thm_AbelianRamsey_christoffelS_isBinary
-- name    : AbelianRamsey.christoffelS_isBinary
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:18:19.7697+00:00
-- url     : https://prove2.me/theorems/b0a44b92-d0e2-5b1d-8593-95d07eab56b9
-- title:
--   Christoffel S is Binary (ARR-2026-13X6JRZ7N49RGA7E)
-- statement:
--   Formalized theorem `AbelianRamsey.christoffelS_isBinary` from **Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime Cubic Separation** (`ARR-2026-13X6JRZ7N49RGA7E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/AbelianRamseyCore.lean` (`ARR-2026-13X6JRZ7N49RGA7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime C", AIRR.SCIENCE record ARR-2026-13X6JRZ7N49RGA7E, https://airr.science/papers/ARR-2026-13X6JRZ7N49RGA7E/ (DOI: 10.5281/zenodo.24641744) — src/lean/AbelianRamseyCore.lean#L629-L644

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem AbelianRamsey.christoffelS_isBinary (r p c : Nat) (hr : 1 ≤ r) (hp : p ≤ r) :
    IsBinaryPrefix (christoffelS r p c) := by sorry

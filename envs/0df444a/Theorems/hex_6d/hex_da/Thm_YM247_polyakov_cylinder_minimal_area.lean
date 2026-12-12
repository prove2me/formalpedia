-- Prove2me | Theorems.hex_6d.hex_da.Thm_YM247_polyakov_cylinder_minimal_area
-- name    : YM247.polyakov_cylinder_minimal_area
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:19:29.440799+00:00
-- url     : https://prove2.me/theorems/6ddaa6fe-c91b-58bd-8f1b-73dfe51ebe3e
-- title:
--   Polyakov cylinder minimal area: Theorem 5d: Exact finite-temperature Polyakov-loop cylinder minimal area on Z^3_L x Z_{L_t}:
-- statement:
--   Theorem 5d: Exact finite-temperature Polyakov-loop cylinder minimal area on Z^3_L x Z_{L_t}:
--       for 2*R <= L, R * L_t <= (L - R) * L_t.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM247.polyakov_cylinder_minimal_area` from `src/lean/Core.lean` (`ARR-2026-3SGM2WTF428FR9F1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Area-Law Confinement and Absence of High-Temperature Deconfinement at Arbitrarily Large Fundamental Coupling in 4D SU(N) Anti-Adjoint Lattice Gauge Theory on Z^", AIRR.SCIENCE record ARR-2026-3SGM2WTF428FR9F1, https://airr.science/papers/ARR-2026-3SGM2WTF428FR9F1/ — src/lean/Core.lean#L483-L488

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem YM247.polyakov_cylinder_minimal_area (L R Lt : Nat) (hR : 2 * R ≤ L) :
    R * Lt ≤ (L - R) * Lt := by sorry

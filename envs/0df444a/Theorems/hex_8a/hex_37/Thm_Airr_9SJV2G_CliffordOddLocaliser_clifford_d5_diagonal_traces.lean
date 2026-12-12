-- Prove2me | Theorems.hex_8a.hex_37.Thm_Airr_9SJV2G_CliffordOddLocaliser_clifford_d5_diagonal_traces
-- name    : Airr_9SJV2G.CliffordOddLocaliser.clifford_d5_diagonal_traces
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:36:14.593+00:00
-- url     : https://prove2.me/theorems/8a3794cb-9021-58db-942c-6bffc6058d9e
-- title:
--   Clifford d5 diagonal traces (ARR-2026-0T8VR98ND49SJV2G)
-- statement:
--   Formalized theorem `Airr_9SJV2G.CliffordOddLocaliser.clifford_d5_diagonal_traces` from **Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers** (`ARR-2026-0T8VR98ND49SJV2G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CliffordOddLocaliser.lean` (`ARR-2026-0T8VR98ND49SJV2G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers", AIRR.SCIENCE record ARR-2026-0T8VR98ND49SJV2G, https://airr.science/papers/ARR-2026-0T8VR98ND49SJV2G/ — src/lean/CliffordOddLocaliser.lean#L434-L439

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem Airr_9SJV2G.CliffordOddLocaliser.clifford_d5_diagonal_traces :
    let L2 := mat16MulI d5L0Int d5L0Int
    mat16TrI d5L0Int = 0 ∧
    mat16TrI L2 = 80 ∧
    mat16TrI (mat16MulI L2 d5L0Int) = 0 := by sorry

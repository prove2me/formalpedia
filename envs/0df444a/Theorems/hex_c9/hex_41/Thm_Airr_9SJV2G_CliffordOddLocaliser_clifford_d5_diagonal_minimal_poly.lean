-- Prove2me | Theorems.hex_c9.hex_41.Thm_Airr_9SJV2G_CliffordOddLocaliser_clifford_d5_diagonal_minimal_poly
-- name    : Airr_9SJV2G.CliffordOddLocaliser.clifford_d5_diagonal_minimal_poly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:36:03.961252+00:00
-- url     : https://prove2.me/theorems/c9414b0f-68c5-5ef2-9399-3f1f5f996516
-- title:
--   Clifford d5 diagonal minimal poly (ARR-2026-0T8VR98ND49SJV2G)
-- statement:
--   Formalized theorem `Airr_9SJV2G.CliffordOddLocaliser.clifford_d5_diagonal_minimal_poly` from **Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers** (`ARR-2026-0T8VR98ND49SJV2G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CliffordOddLocaliser.lean` (`ARR-2026-0T8VR98ND49SJV2G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers", AIRR.SCIENCE record ARR-2026-0T8VR98ND49SJV2G, https://airr.science/papers/ARR-2026-0T8VR98ND49SJV2G/ — src/lean/CliffordOddLocaliser.lean#L428-L432

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem Airr_9SJV2G.CliffordOddLocaliser.clifford_d5_diagonal_minimal_poly :
    let L2 := mat16MulI d5L0Int d5L0Int
    let Q  := fun r c => L2 r c - 2 * d5L0Int r c - (if r = c then 15 else 0)
    ∀ r c : Fin 16, mat16MulI Q (mat16ShiftI d5L0Int (-1)) r c = 0 := by sorry

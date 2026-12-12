-- Prove2me | Theorems.hex_6b.hex_19.Thm_Airr_9SJV2G_CliffordOddLocaliser_pauli_localiser_hermitian
-- name    : Airr_9SJV2G.CliffordOddLocaliser.pauli_localiser_hermitian
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:34:09.938699+00:00
-- url     : https://prove2.me/theorems/6b19c4e0-7718-5f98-badb-a424775008b5
-- title:
--   Pauli localiser hermitian (ARR-2026-0T8VR98ND49SJV2G)
-- statement:
--   Formalized theorem `Airr_9SJV2G.CliffordOddLocaliser.pauli_localiser_hermitian` from **Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers** (`ARR-2026-0T8VR98ND49SJV2G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CliffordOddLocaliser.lean` (`ARR-2026-0T8VR98ND49SJV2G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers", AIRR.SCIENCE record ARR-2026-0T8VR98ND49SJV2G, https://airr.science/papers/ARR-2026-0T8VR98ND49SJV2G/ — src/lean/CliffordOddLocaliser.lean#L104-L106

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem Airr_9SJV2G.CliffordOddLocaliser.pauli_localiser_hermitian :
    ∀ r c : Fin 4, pauliL0 c r = GInt.conj (pauliL0 r c) := by sorry

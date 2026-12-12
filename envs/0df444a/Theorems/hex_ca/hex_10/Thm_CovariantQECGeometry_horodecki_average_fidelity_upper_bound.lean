-- Prove2me | Theorems.hex_ca.hex_10.Thm_CovariantQECGeometry_horodecki_average_fidelity_upper_bound
-- name    : CovariantQECGeometry.horodecki_average_fidelity_upper_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:50:19.250476+00:00
-- url     : https://prove2.me/theorems/ca105fa1-23af-5ca3-86ea-615bbeb9f86a
-- title:
--   Horodecki average fidelity upper bound: 22. Horodecki average-fidelity upper bound & Pauli-channel reversal:
-- statement:
--   22. Horodecki average-fidelity upper bound & Pauli-channel reversal:
--       1 - F_avg = (K/(K+1))*(1 - F_e) and F_e <= F_avg with equality iff F_e = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CovariantQECGeometry.horodecki_average_fidelity_upper_bound` from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L441-L451

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.horodecki_average_fidelity_upper_bound (K p q : Int) (hK : 1 ≤ K) (hpq : p ≤ q) :
    (K + 1) * q - (K * p + q) = K * (q - p)
    ∧ (K + 1) * p ≤ K * p + q
    ∧ ((K + 1) * p = K * p + q ↔ p = q)
    ∧ 0 < K + 1 := by sorry

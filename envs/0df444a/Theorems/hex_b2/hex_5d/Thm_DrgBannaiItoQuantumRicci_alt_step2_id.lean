-- Prove2me | Theorems.hex_b2.hex_5d.Thm_DrgBannaiItoQuantumRicci_alt_step2_id
-- name    : DrgBannaiItoQuantumRicci.alt_step2_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:51:58.700654+00:00
-- url     : https://prove2.me/theorems/b25d01f6-a4b8-5ab7-9701-325ff7766633
-- title:
--   Alt step2 id (ARR-2026-75DC6J4B258428GV)
-- statement:
--   Formalized theorem `DrgBannaiItoQuantumRicci.alt_step2_id` from **The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Feit-Higman Sign Dichotomy, and Cospectral Separation of Doob and Twisted Grassmann Graphs** (`ARR-2026-75DC6J4B258428GV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DrgBannaiItoQuantumRicci.lean` (`ARR-2026-75DC6J4B258428GV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Fe", AIRR.SCIENCE record ARR-2026-75DC6J4B258428GV, https://airr.science/papers/ARR-2026-75DC6J4B258428GV/ — lean/DrgBannaiItoQuantumRicci.lean#L411-L416

theorem DrgBannaiItoQuantumRicci.alt_step2_id (q X : Int) :
    (q * q * (q * q + 1) - 2) * ((2 * q * q * q - 3) * (X * X))
      - (q * (q + 1) * X) * (q * (q + 1) * X) * (q * q - 1)
      = ((q * q * (q * q + 1) - 2) * (2 * q * q * q - 3)
         - q * q * ((q + 1) * (q + 1)) * (q * q - 1)) * (X * X) := by sorry

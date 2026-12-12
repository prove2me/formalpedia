-- Prove2me | Theorems.hex_78.hex_c0.Thm_DrgBannaiItoQuantumRicci_hdp_poly_id
-- name    : DrgBannaiItoQuantumRicci.hdp_poly_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:52:36.883679+00:00
-- url     : https://prove2.me/theorems/78c01ee1-90ba-55a2-9fb3-1d5b6f03fc8a
-- title:
--   Hdp poly id (ARR-2026-75DC6J4B258428GV)
-- statement:
--   Formalized theorem `DrgBannaiItoQuantumRicci.hdp_poly_id` from **The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Feit-Higman Sign Dichotomy, and Cospectral Separation of Doob and Twisted Grassmann Graphs** (`ARR-2026-75DC6J4B258428GV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DrgBannaiItoQuantumRicci.lean` (`ARR-2026-75DC6J4B258428GV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Fe", AIRR.SCIENCE record ARR-2026-75DC6J4B258428GV, https://airr.science/papers/ARR-2026-75DC6J4B258428GV/ — lean/DrgBannaiItoQuantumRicci.lean#L618-L622

theorem DrgBannaiItoQuantumRicci.hdp_poly_id (q : Int) :
    ((q * q + 1) * (q * q + q + 1) - 2) * (2 * q * q * q - 3)
      - q * q * q * ((q + 1) * (q + 1) * (q + 1))
      = q * q * q * (q * q * (2 * (q * q) + q + 1) - 4 * q - 6) - 6 * (q * q) - 3 * q + 3 := by sorry

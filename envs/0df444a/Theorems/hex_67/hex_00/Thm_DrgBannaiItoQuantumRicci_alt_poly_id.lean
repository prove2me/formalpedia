-- Prove2me | Theorems.hex_67.hex_00.Thm_DrgBannaiItoQuantumRicci_alt_poly_id
-- name    : DrgBannaiItoQuantumRicci.alt_poly_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:51:40.048987+00:00
-- url     : https://prove2.me/theorems/6700a8ad-26bb-5215-9893-ea83a9e225c4
-- title:
--   Alt poly id (ARR-2026-75DC6J4B258428GV)
-- statement:
--   Formalized theorem `DrgBannaiItoQuantumRicci.alt_poly_id` from **The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Feit-Higman Sign Dichotomy, and Cospectral Separation of Doob and Twisted Grassmann Graphs** (`ARR-2026-75DC6J4B258428GV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DrgBannaiItoQuantumRicci.lean` (`ARR-2026-75DC6J4B258428GV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Fe", AIRR.SCIENCE record ARR-2026-75DC6J4B258428GV, https://airr.science/papers/ARR-2026-75DC6J4B258428GV/ — lean/DrgBannaiItoQuantumRicci.lean#L398-L403

theorem DrgBannaiItoQuantumRicci.alt_poly_id (q : Int) :
    (q * q * (q * q + 1) - 2) * (2 * q * q * q - 3)
      - q * q * ((q + 1) * (q + 1)) * (q * q - 1)
      = (q * q * q * q * q) * ((q - 2) * (2 * q + 3))
        + (q * q) * (3 * (q * q) * (q - 1) + q * (3 * (q * q) - 2) - 2) + 6 := by sorry

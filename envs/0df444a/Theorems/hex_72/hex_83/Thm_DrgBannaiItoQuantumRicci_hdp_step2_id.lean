-- Prove2me | Theorems.hex_72.hex_83.Thm_DrgBannaiItoQuantumRicci_hdp_step2_id
-- name    : DrgBannaiItoQuantumRicci.hdp_step2_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:52:50.446485+00:00
-- url     : https://prove2.me/theorems/7283f360-e455-5a83-b718-b181a1d98382
-- title:
--   Hdp step2 id (ARR-2026-75DC6J4B258428GV)
-- statement:
--   Formalized theorem `DrgBannaiItoQuantumRicci.hdp_step2_id` from **The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Feit-Higman Sign Dichotomy, and Cospectral Separation of Doob and Twisted Grassmann Graphs** (`ARR-2026-75DC6J4B258428GV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DrgBannaiItoQuantumRicci.lean` (`ARR-2026-75DC6J4B258428GV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Fe", AIRR.SCIENCE record ARR-2026-75DC6J4B258428GV, https://airr.science/papers/ARR-2026-75DC6J4B258428GV/ — lean/DrgBannaiItoQuantumRicci.lean#L630-L635

theorem DrgBannaiItoQuantumRicci.hdp_step2_id (q X : Int) :
    ((q * q + 1) * (q * q + q + 1) - 2) * (q * ((2 * q * q * q - 3) * (X * X)))
      - (q + 1) * ((q * q * (q + 1) * X) * (q * q * (q + 1) * X))
      = (((q * q + 1) * (q * q + q + 1) - 2) * (2 * q * q * q - 3)
         - q * q * q * ((q + 1) * (q + 1) * (q + 1))) * (q * (X * X)) := by sorry

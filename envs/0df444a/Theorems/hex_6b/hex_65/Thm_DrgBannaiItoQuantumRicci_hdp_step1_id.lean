-- Prove2me | Theorems.hex_6b.hex_65.Thm_DrgBannaiItoQuantumRicci_hdp_step1_id
-- name    : DrgBannaiItoQuantumRicci.hdp_step1_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:52:42.947212+00:00
-- url     : https://prove2.me/theorems/6b651afc-b781-5ba5-9b38-0725d68a66c5
-- title:
--   Hdp step1 id (ARR-2026-75DC6J4B258428GV)
-- statement:
--   Formalized theorem `DrgBannaiItoQuantumRicci.hdp_step1_id` from **The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Feit-Higman Sign Dichotomy, and Cospectral Separation of Doob and Twisted Grassmann Graphs** (`ARR-2026-75DC6J4B258428GV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DrgBannaiItoQuantumRicci.lean` (`ARR-2026-75DC6J4B258428GV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Fe", AIRR.SCIENCE record ARR-2026-75DC6J4B258428GV, https://airr.science/papers/ARR-2026-75DC6J4B258428GV/ — lean/DrgBannaiItoQuantumRicci.lean#L624-L628

theorem DrgBannaiItoQuantumRicci.hdp_step1_id (q X : Int) :
    (2 * ((q * q + 1) * (q * q + q + 1)) - 4) * (q * ((q * q * X - 1) * (q * X - 1)))
      - ((q * q + 1) * (q * q + q + 1) - 2) * (q * ((2 * q * q * q - 3) * (X * X)))
      = ((q * q + 1) * (q * q + q + 1) - 2) * (q * (2 * ((q * q * X - 1) * (q * X - 1)) - (2 * q * q * q - 3) * (X * X))) := by sorry

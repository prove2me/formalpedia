-- Prove2me | Theorems.hex_bf.hex_1d.Thm_DrgBannaiItoQuantumRicci_nonneg_prod3
-- name    : DrgBannaiItoQuantumRicci.nonneg_prod3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:50:24.959324+00:00
-- url     : https://prove2.me/theorems/bf1de114-cc58-54a4-88a1-a42a4e99abd7
-- title:
--   Nonneg prod3 (ARR-2026-75DC6J4B258428GV)
-- statement:
--   Formalized theorem `DrgBannaiItoQuantumRicci.nonneg_prod3` from **The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Feit-Higman Sign Dichotomy, and Cospectral Separation of Doob and Twisted Grassmann Graphs** (`ARR-2026-75DC6J4B258428GV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DrgBannaiItoQuantumRicci.lean` (`ARR-2026-75DC6J4B258428GV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Fe", AIRR.SCIENCE record ARR-2026-75DC6J4B258428GV, https://airr.science/papers/ARR-2026-75DC6J4B258428GV/ — lean/DrgBannaiItoQuantumRicci.lean#L35-L36

theorem DrgBannaiItoQuantumRicci.nonneg_prod3 {a b c : Int} (ha : a ≥ 0) (hb : b ≥ 0) (hc : c ≥ 0) : a * b * c ≥ 0 := by sorry

-- Prove2me | Theorems.hex_65.hex_f5.Thm_DrgBannaiItoQuantumRicci_nonneg_prod4
-- name    : DrgBannaiItoQuantumRicci.nonneg_prod4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:53:03.880052+00:00
-- url     : https://prove2.me/theorems/65f5fd66-d502-5502-b2e4-30d58abea194
-- title:
--   Nonneg prod4 (ARR-2026-75DC6J4B258428GV)
-- statement:
--   Formalized theorem `DrgBannaiItoQuantumRicci.nonneg_prod4` from **The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Feit-Higman Sign Dichotomy, and Cospectral Separation of Doob and Twisted Grassmann Graphs** (`ARR-2026-75DC6J4B258428GV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DrgBannaiItoQuantumRicci.lean` (`ARR-2026-75DC6J4B258428GV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Fe", AIRR.SCIENCE record ARR-2026-75DC6J4B258428GV, https://airr.science/papers/ARR-2026-75DC6J4B258428GV/ — lean/DrgBannaiItoQuantumRicci.lean#L38-L40

theorem DrgBannaiItoQuantumRicci.nonneg_prod4 {a b c d : Int} (ha : a ≥ 0) (hb : b ≥ 0) (hc : c ≥ 0) (hd : d ≥ 0) :
    a * b * c * d ≥ 0 := by sorry

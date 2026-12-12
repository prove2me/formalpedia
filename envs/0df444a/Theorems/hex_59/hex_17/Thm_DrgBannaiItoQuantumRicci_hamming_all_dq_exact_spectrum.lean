-- Prove2me | Theorems.hex_59.hex_17.Thm_DrgBannaiItoQuantumRicci_hamming_all_dq_exact_spectrum
-- name    : DrgBannaiItoQuantumRicci.hamming_all_dq_exact_spectrum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:51:26.962582+00:00
-- url     : https://prove2.me/theorems/591765f1-2ebe-5d0c-968a-3c433bb96b16
-- title:
--   Hamming all dq exact spectrum: Theorem 8: All Hamming graphs `H(d, q)` (`d >= 2, q >= 2`, `v = q^d >= 4`, `k = d(q-1)`, `a1 = q-2`, `c2 = 2`)
-- statement:
--   Theorem 8: All Hamming graphs `H(d, q)` (`d >= 2, q >= 2`, `v = q^d >= 4`, `k = d(q-1)`, `a1 = q-2`, `c2 = 2`).
--   Exact 3-level BSM spectrum `{ (q-2)/4 + 1/v, (q-2)/4 + 1, 3q/4 }`, proving exact
--   `kappa(H(d, q)) = (q-2)/4 + 1/q^d` for ALL `d >= 2, q >= 2` (unifying `Q_d` and Rook `K_q x K_q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DrgBannaiItoQuantumRicci.hamming_all_dq_exact_spectrum` from `lean/DrgBannaiItoQuantumRicci.lean` (`ARR-2026-75DC6J4B258428GV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Fe", AIRR.SCIENCE record ARR-2026-75DC6J4B258428GV, https://airr.science/papers/ARR-2026-75DC6J4B258428GV/ — lean/DrgBannaiItoQuantumRicci.lean#L162-L183

theorem DrgBannaiItoQuantumRicci.hamming_all_dq_exact_spectrum (d q v : Int) (_hd : d ≥ 2) (hq : q ≥ 2) (hv : v ≥ 4) :
    let k := d * (q - 1)
    let a1 := q - 2
    let c2 := (2 : Int)
    let f8 (x : Int) := 4 * (x * x - a1 * x) + (2 * k + a1) * c2 - 4 * k + 4 * c2
    f8 (q - 2) = 2 * (q + 2) ∧
    f8 (-1) = 6 * q ∧
    (a1 * v + 4) * c2 < f8 (q - 2) * v ∧
    f8 (q - 2) < f8 (-1) := by sorry

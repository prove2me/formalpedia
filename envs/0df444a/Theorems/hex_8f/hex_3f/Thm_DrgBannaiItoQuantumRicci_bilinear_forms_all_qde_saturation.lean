-- Prove2me | Theorems.hex_8f.hex_3f.Thm_DrgBannaiItoQuantumRicci_bilinear_forms_all_qde_saturation
-- name    : DrgBannaiItoQuantumRicci.bilinear_forms_all_qde_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:01:10.13215+00:00
-- url     : https://prove2.me/theorems/8f3f66f0-5679-548d-9f71-e9e3b8f2f598
-- title:
--   Bilinear forms all qde saturation: Theorem 12: All Bilinear Forms graphs `H_q(d, e)` (`q >= 2`, `A = [d]_q >= 3`, `B = [e]_q >= 3`)
-- statement:
--   Theorem 12: All Bilinear Forms graphs `H_q(d, e)` (`q >= 2`, `A = [d]_q >= 3`, `B = [e]_q >= 3`).
--   With `N(w)` the exact `(q-1)`-blowup of `K_A □ K_B`, all four excited eigenvalues
--   (`x_0 = -1`, `x_1 = (q-1)(A-1)-1`, `x_2 = (q-1)(B-1)-1`, `x_3 = -q`) strictly exceed `a1/4 + 1 > a1/4 + 1/v`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DrgBannaiItoQuantumRicci.bilinear_forms_all_qde_saturation` from `lean/DrgBannaiItoQuantumRicci.lean` (`ARR-2026-75DC6J4B258428GV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Fe", AIRR.SCIENCE record ARR-2026-75DC6J4B258428GV, https://airr.science/papers/ARR-2026-75DC6J4B258428GV/ — lean/DrgBannaiItoQuantumRicci.lean#L305-L375

theorem DrgBannaiItoQuantumRicci.bilinear_forms_all_qde_saturation (q A B : Int) (hq : q ≥ 2) (hA : A ≥ 3) (hB : B ≥ 3) :
    let k := (q - 1) * A * B
    let a1 := (q - 1) * (A + B - 1) - 1
    let c2 := q * (q + 1)
    let f4c (x : Int) := 4 * (x * x - a1 * x) + (2 * k + a1) * c2 - 4 * k + 4 * c2
    f4c ((q - 1) * (A - 1) - 1) > (a1 + 4) * c2 ∧
    f4c ((q - 1) * (B - 1) - 1) > (a1 + 4) * c2 ∧
    f4c (-1)                    > (a1 + 4) * c2 ∧
    f4c (-q)                    > (a1 + 4) * c2 := by sorry

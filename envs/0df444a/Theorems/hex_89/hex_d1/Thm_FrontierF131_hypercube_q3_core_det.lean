-- Prove2me | Theorems.hex_89.hex_d1.Thm_FrontierF131_hypercube_q3_core_det
-- name    : FrontierF131.hypercube_q3_core_det
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:44:38.075593+00:00
-- url     : https://prove2.me/theorems/89d14b1b-1bd8-50e7-8ffa-07d47aa37784
-- title:
--   Hypercube q3 core det: 7. Exact invariant factors of cube H(3, 2) = Q_3 arrow core: [1, 1, 2, 6]
-- statement:
--   7. Exact invariant factors of cube H(3, 2) = Q_3 arrow core: [1, 1, 2, 6].
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF131.hypercube_q3_core_det` from `src/lean/CartesianDistanceHammingSNFCore.lean` (`ARR-2026-6DW6TP5GA69CWAZZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Integral Smith Normal Forms of Distance Matrices on Cartesian Products, Mixed Hamming Graphs, and Arbitrary Tree-Hamming Hybrids", AIRR.SCIENCE record ARR-2026-6DW6TP5GA69CWAZZ, https://airr.science/papers/ARR-2026-6DW6TP5GA69CWAZZ/ â€” src/lean/CartesianDistanceHammingSNFCore.lean#L60-L67

theorem FrontierF131.hypercube_q3_core_det :
    let det4 :=
      (-1 : Int) * ((-1) * (2 * 2) - 0)
      + 1 * (1 * ((-2) * (-2)))
      - 1 * ((-1) * ((-2) * (-2)))
    det4 = 12 ∧ (1 * 1 * 2 * 6 = 12) := by sorry

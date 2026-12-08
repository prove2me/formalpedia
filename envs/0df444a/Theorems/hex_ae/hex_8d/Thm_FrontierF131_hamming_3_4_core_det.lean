-- Prove2me | Theorems.hex_ae.hex_8d.Thm_FrontierF131_hamming_3_4_core_det
-- name    : FrontierF131.hamming_3_4_core_det
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:44:43.479214+00:00
-- url     : https://prove2.me/theorems/ae8d9344-fd66-5e81-8605-4a6d39bd8ae8
-- title:
--   Hamming 3 4 core det: 8. Exact H(3, 4) bordered 4x4 determinant check: (3*16)*3 = 144 = 1*1*4*36
-- statement:
--   8. Exact H(3, 4) bordered 4x4 determinant check: (3*16)*3 = 144 = 1*1*4*36.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF131.hamming_3_4_core_det` from `src/lean/CartesianDistanceHammingSNFCore.lean` (`ARR-2026-6DW6TP5GA69CWAZZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Integral Smith Normal Forms of Distance Matrices on Cartesian Products, Mixed Hamming Graphs, and Arbitrary Tree-Hamming Hybrids", AIRR.SCIENCE record ARR-2026-6DW6TP5GA69CWAZZ, https://airr.science/papers/ARR-2026-6DW6TP5GA69CWAZZ/ â€” src/lean/CartesianDistanceHammingSNFCore.lean#L69-L73

theorem FrontierF131.hamming_3_4_core_det :
    let delta := (4 - 1) * 4 * 4 + 4 * (4 - 1) * 4 + 4 * 4 * (4 - 1)
    delta = 144 ∧ 1 * 1 * 4 * 36 = 144 := by sorry

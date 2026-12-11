-- Prove2me | Theorems.hex_86.hex_71.Thm_QuantumCloningEstimation_clone_plus_conjugation_beats_kernel
-- name    : QuantumCloningEstimation.clone_plus_conjugation_beats_kernel
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:11:05.408927+00:00
-- url     : https://prove2.me/theorems/86712a97-0507-5b0c-866e-a2725f38b8a0
-- title:
--   Clone plus conjugation beats kernel: Theorem 14 (Thm 4.1a): Exact 2D invariant-subspace largest eigenvalue for joint
-- statement:
--   Theorem 14 (Thm 4.1a): Exact 2D invariant-subspace largest eigenvalue for joint
--       Cloning + Complex Conjugation strictly exceeds w2 (the ker(P01) ceiling).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCloningEstimation.clone_plus_conjugation_beats_kernel` from `src/lean/QuantumCloningEstimation.lean` (`ARR-2026-0P333532DY9ZMAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Cloning and State-Estimation Geometry: Arbitrary-Weight Universal Secular Closure, Sharp Free Anti-Clone Thresholds, All-d/All-M O(d) Real-State P", AIRR.SCIENCE record ARR-2026-0P333532DY9ZMAZT, https://airr.science/papers/ARR-2026-0P333532DY9ZMAZT/ — src/lean/QuantumCloningEstimation.lean#L211-L220

theorem QuantumCloningEstimation.clone_plus_conjugation_beats_kernel (d w1 w2 : Int)
    (hd : 2 ≤ d) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    (w1 * d) * (w1 * d) + 4 * w2 * (w1 + w2) - (2 * w2 - w1 * d) * (2 * w2 - w1 * d)
      = 4 * w1 * w2 * (d + 1) ∧
    0 < 4 * w1 * w2 * (d + 1) := by sorry

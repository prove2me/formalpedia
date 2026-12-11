-- Prove2me | Theorems.hex_8e.hex_01.Thm_QuantumCloningEstimation_clone_plus_anticlone_strict_tradeoff
-- name    : QuantumCloningEstimation.clone_plus_anticlone_strict_tradeoff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:11:11.575543+00:00
-- url     : https://prove2.me/theorems/8e01fa10-40a8-5714-82cb-350b381f1791
-- title:
--   Clone plus anticlone strict tradeoff: Theorem 15 (Thm 4.1b): Exact discriminant positivity and strict anti-clone tradeoff
-- statement:
--   Theorem 15 (Thm 4.1b): Exact discriminant positivity and strict anti-clone tradeoff
--       for 1 -> (1 clone + 1 anti-clone) (K = 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCloningEstimation.clone_plus_anticlone_strict_tradeoff` from `src/lean/QuantumCloningEstimation.lean` (`ARR-2026-0P333532DY9ZMAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Cloning and State-Estimation Geometry: Arbitrary-Weight Universal Secular Closure, Sharp Free Anti-Clone Thresholds, All-d/All-M O(d) Real-State P", AIRR.SCIENCE record ARR-2026-0P333532DY9ZMAZT, https://airr.science/papers/ARR-2026-0P333532DY9ZMAZT/ — src/lean/QuantumCloningEstimation.lean#L222-L244

theorem QuantumCloningEstimation.clone_plus_anticlone_strict_tradeoff (d w1 w2 : Int)
    (hd : 2 ≤ d) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    0 < d * d * (w1 + w2) * (w1 + w2) - 4 * w1 * w2 ∧
    d * d * (w1 + w2) * (w1 + w2) - 4 * w1 * w2 < d * d * (w1 + w2) * (w1 + w2) := by sorry

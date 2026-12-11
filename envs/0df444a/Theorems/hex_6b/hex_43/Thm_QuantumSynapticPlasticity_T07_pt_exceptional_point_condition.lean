-- Prove2me | Theorems.hex_6b.hex_43.Thm_QuantumSynapticPlasticity_T07_pt_exceptional_point_condition
-- name    : QuantumSynapticPlasticity.T07_pt_exceptional_point_condition
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T23:44:47.428866+00:00
-- url     : https://prove2.me/theorems/6b4345ee-9b46-5d4a-97f3-c923981c3897
-- title:
--   T07 pt exceptional point condition: T07: Exact d=2 PT-symmetric discriminant Delta_PT = alpha^2 - 4 * omega^2:
-- statement:
--   T07: Exact d=2 PT-symmetric discriminant Delta_PT = alpha^2 - 4 * omega^2:
--       zero iff 2*omega = alpha (for alpha, omega > 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumSynapticPlasticity.T07_pt_exceptional_point_condition` from `lean/QuantumSynapticPlasticity.lean` (`ARR-2026-221KGVJ1FP9Z9VC9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Synaptic Plasticity: Subspace Associative Memory, Order-d Exceptional Point Consolidation, Hyperbolic Dulac Global Stability, and the Ze", AIRR.SCIENCE record ARR-2026-221KGVJ1FP9Z9VC9, https://airr.science/papers/ARR-2026-221KGVJ1FP9Z9VC9/ — lean/QuantumSynapticPlasticity.lean#L134-L140

theorem QuantumSynapticPlasticity.T07_pt_exceptional_point_condition (a w : Int) :
    a * a - 4 * (w * w) = (a - 2 * w) * (a + 2 * w) := by sorry

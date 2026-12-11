-- Prove2me | Theorems.hex_92.hex_cd.Thm_QuantumSynapticPlasticity_T32_zeno_purification_gain_pos
-- name    : QuantumSynapticPlasticity.T32_zeno_purification_gain_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T23:46:29.461548+00:00
-- url     : https://prove2.me/theorems/92cd7688-6509-597e-a7df-699708a94c18
-- title:
--   T32 zeno purification gain pos: T32: Exact dephasing purification gain Delta P = 1 - P(0+) = 1/2 - alpha^2/(8*omega^2) > 0
-- statement:
--   T32: Exact dephasing purification gain Delta P = 1 - P(0+) = 1/2 - alpha^2/(8*omega^2) > 0
--       for all working-memory frequencies 2*omega > alpha > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumSynapticPlasticity.T32_zeno_purification_gain_pos` from `lean/QuantumSynapticPlasticity.lean` (`ARR-2026-221KGVJ1FP9Z9VC9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Synaptic Plasticity: Subspace Associative Memory, Order-d Exceptional Point Consolidation, Hyperbolic Dulac Global Stability, and the Ze", AIRR.SCIENCE record ARR-2026-221KGVJ1FP9Z9VC9, https://airr.science/papers/ARR-2026-221KGVJ1FP9Z9VC9/ — lean/QuantumSynapticPlasticity.lean#L431-L435

theorem QuantumSynapticPlasticity.T32_zeno_purification_gain_pos (a w : Int) (ha : 0 < a) (hpt : a < 2 * w) :
    0 < 4 * (w * w) - a * a := by sorry

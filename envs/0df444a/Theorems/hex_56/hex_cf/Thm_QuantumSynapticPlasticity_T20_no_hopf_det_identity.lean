-- Prove2me | Theorems.hex_56.hex_cf.Thm_QuantumSynapticPlasticity_T20_no_hopf_det_identity
-- name    : QuantumSynapticPlasticity.T20_no_hopf_det_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T23:44:11.155011+00:00
-- url     : https://prove2.me/theorems/56cf3cbb-b88f-59ea-abb3-1ffe80da5f6a
-- title:
--   T20 no hopf det identity: T20: Unconditional No-Hopf Jacobian determinant identity (Theorem 4b):
-- statement:
--   T20: Unconditional No-Hopf Jacobian determinant identity (Theorem 4b):
--       Cleared by (a*z + gp): det(J)*(a*z + gp) = 2*a*z*(a*z + gp)^2 + w^2*gp > 0!
--       Algebraic identity substituting y = -w*z/(a*z + gp) into w + a*y = w*gp/(a*z + gp).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumSynapticPlasticity.T20_no_hopf_det_identity` from `lean/QuantumSynapticPlasticity.lean` (`ARR-2026-221KGVJ1FP9Z9VC9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Synaptic Plasticity: Subspace Associative Memory, Order-d Exceptional Point Consolidation, Hyperbolic Dulac Global Stability, and the Ze", AIRR.SCIENCE record ARR-2026-221KGVJ1FP9Z9VC9, https://airr.science/papers/ARR-2026-221KGVJ1FP9Z9VC9/ — lean/QuantumSynapticPlasticity.lean#L277-L284

theorem QuantumSynapticPlasticity.T20_no_hopf_det_identity (a z gp w : Int) :
    w * (a * z + gp) - a * (w * z) = w * gp := by sorry

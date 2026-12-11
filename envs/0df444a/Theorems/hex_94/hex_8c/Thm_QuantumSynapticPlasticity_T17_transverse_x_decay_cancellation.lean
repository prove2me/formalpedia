-- Prove2me | Theorems.hex_94.hex_8c.Thm_QuantumSynapticPlasticity_T17_transverse_x_decay_cancellation
-- name    : QuantumSynapticPlasticity.T17_transverse_x_decay_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T23:44:05.218707+00:00
-- url     : https://prove2.me/theorems/948caf35-960e-5859-891d-494c0918532b
-- title:
--   T17 transverse x decay cancellation: T17: MASTER 3D TRANSVERSE DECAY CANCELLATION IDENTITY (Theorem 4c):
-- statement:
--   T17: MASTER 3D TRANSVERSE DECAY CANCELLATION IDENTITY (Theorem 4c):
--       For D = 1 - x^2 - y^2 - z^2 > 0, D_dot = -2*a*z*D + 2*gp*(x^2 + y^2),
--       and 2*x_dot/x = -2*a*z - 2*gp, the numerator of d/dt ln(x^2 / D) cancels -2*a*z*D identically:
--       D*(-2*a*z - 2*gp) - (-2*a*z*D + 2*gp*(x2 + y2)) = -2*gp*(D + x2 + y2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumSynapticPlasticity.T17_transverse_x_decay_cancellation` from `lean/QuantumSynapticPlasticity.lean` (`ARR-2026-221KGVJ1FP9Z9VC9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Synaptic Plasticity: Subspace Associative Memory, Order-d Exceptional Point Consolidation, Hyperbolic Dulac Global Stability, and the Ze", AIRR.SCIENCE record ARR-2026-221KGVJ1FP9Z9VC9, https://airr.science/papers/ARR-2026-221KGVJ1FP9Z9VC9/ — lean/QuantumSynapticPlasticity.lean#L245-L256

theorem QuantumSynapticPlasticity.T17_transverse_x_decay_cancellation (a gp x2 y2 z D : Int) :
    D * ((-2) * a * z - 2 * gp) - ((-2) * a * z * D + 2 * gp * (x2 + y2)) =
      (-2) * gp * (D + x2 + y2) := by sorry

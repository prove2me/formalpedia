-- Prove2me | Theorems.hex_5a.hex_8c.Thm_QuantumSynapticPlasticity_T13_bloch_deficit_derivative_identity
-- name    : QuantumSynapticPlasticity.T13_bloch_deficit_derivative_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T23:43:53.409379+00:00
-- url     : https://prove2.me/theorems/5a8c1b6a-414d-5a13-862b-d9944c868af1
-- title:
--   T13 bloch deficit derivative identity: T13: Exact Bloch-ball purity-deficit derivative identity:
-- statement:
--   T13: Exact Bloch-ball purity-deficit derivative identity:
--       -2*(y*fy + z*fz) where fy = -(a*z + gp)*y - w*z, fz = a*(1 - z^2) + w*y
--       cancels all w*y*z terms and equals -2*a*z*(1 - y^2 - z^2) + 2*gp*y^2.
--       (Here a represents alpha/2, scaled by D=1 for integers.)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumSynapticPlasticity.T13_bloch_deficit_derivative_identity` from `lean/QuantumSynapticPlasticity.lean` (`ARR-2026-221KGVJ1FP9Z9VC9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Synaptic Plasticity: Subspace Associative Memory, Order-d Exceptional Point Consolidation, Hyperbolic Dulac Global Stability, and the Ze", AIRR.SCIENCE record ARR-2026-221KGVJ1FP9Z9VC9, https://airr.science/papers/ARR-2026-221KGVJ1FP9Z9VC9/ — lean/QuantumSynapticPlasticity.lean#L187-L205

theorem QuantumSynapticPlasticity.T13_bloch_deficit_derivative_identity (a gp w y z : Int) :
    (-2) * (y * (-(a * z + gp) * y - w * z) + z * (a * (1 - z * z) + w * y)) =
      (-2) * a * z * (1 - y * y - z * z) + 2 * gp * (y * y) := by sorry

-- Prove2me | Theorems.hex_86.hex_4d.Thm_QuantumImmunology_T23_mub_stealth_above_random
-- name    : QuantumImmunology.T23_mub_stealth_above_random
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:21:00.230838+00:00
-- url     : https://prove2.me/theorems/864d5465-3cd4-5477-b409-5da2f3c10321
-- title:
--   T23 mub stealth above random: T23: MUB stealth equilibrium strictly exceeds random affinity 1/d:
-- statement:
--   T23: MUB stealth equilibrium strictly exceeds random affinity 1/d:
--       At p = 1/d (scaled by d), d*Q(1/d) = -alpha*(d - 1) < 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumImmunology.T23_mub_stealth_above_random` from `lean/QuantumImmunology.lean` (`ARR-2026-3AJ7HA7W779B3V4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Immunology: Bipartite Determinantal Volterra Invariants, Quadrature Red Queen Integrability, Global Bipartite Burg Homeostasis, Mutually", AIRR.SCIENCE record ARR-2026-3AJ7HA7W779B3V4Z, https://airr.science/papers/ARR-2026-3AJ7HA7W779B3V4Z/ — lean/QuantumImmunology.lean#L326-L337

theorem QuantumImmunology.T23_mub_stealth_above_random (alpha g d : Int)
    (ha : 0 < alpha) (hd : 2 ≤ d) :
    let Qd := alpha - d * (alpha - g) - d * g
    Qd = -(alpha * (d - 1)) ∧ Qd < 0 := by sorry

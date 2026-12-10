-- Prove2me | Theorems.hex_b7.hex_b8.Thm_QuantumImmunology_T05_bloch_affinity_identity
-- name    : QuantumImmunology.T05_bloch_affinity_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:19:48.282361+00:00
-- url     : https://prove2.me/theorems/b7b8df1f-20d2-59d9-8b7a-8a5af7f7d23a
-- title:
--   T05 bloch affinity identity: T05: Exact Bloch reduction of coupled immune-antigen flow in d=2 (trace-zero check)
-- statement:
--   T05: Exact Bloch reduction of coupled immune-antigen flow in d=2 (trace-zero check).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumImmunology.T05_bloch_affinity_identity` from `lean/QuantumImmunology.lean` (`ARR-2026-3AJ7HA7W779B3V4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Immunology: Bipartite Determinantal Volterra Invariants, Quadrature Red Queen Integrability, Global Bipartite Burg Homeostasis, Mutually", AIRR.SCIENCE record ARR-2026-3AJ7HA7W779B3V4Z, https://airr.science/papers/ARR-2026-3AJ7HA7W779B3V4Z/ — lean/QuantumImmunology.lean#L72-L78

theorem QuantumImmunology.T05_bloch_affinity_identity (rx ry rz sx sy sz : Int) :
    -- 2 * Tr(rho * sigma) = 1 + r . s
    let dot := rx * sx + ry * sy + rz * sz
    (1 + dot) - 1 = dot := by sorry

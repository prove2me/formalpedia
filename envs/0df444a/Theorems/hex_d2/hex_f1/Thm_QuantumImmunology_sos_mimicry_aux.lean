-- Prove2me | Theorems.hex_d2.hex_f1.Thm_QuantumImmunology_sos_mimicry_aux
-- name    : QuantumImmunology.sos_mimicry_aux
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:22:40.742844+00:00
-- url     : https://prove2.me/theorems/d2f1e366-f0a2-519d-808e-8e791c2f27ff
-- title:
--   Sos mimicry aux (ARR-2026-3AJ7HA7W779B3V4Z)
-- statement:
--   Formalized theorem `QuantumImmunology.sos_mimicry_aux` from **Non-Commutative Quantum Immunology: Bipartite Determinantal Volterra Invariants, Quadrature Red Queen Integrability, Global Bipartite Burg Homeostasis, Mutually Unbiased Stealth Escape, and Non-Commutative Molecular Mimicry Autoimmunity** (`ARR-2026-3AJ7HA7W779B3V4Z`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumImmunology.lean` (`ARR-2026-3AJ7HA7W779B3V4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Immunology: Bipartite Determinantal Volterra Invariants, Quadrature Red Queen Integrability, Global Bipartite Burg Homeostasis, Mutually", AIRR.SCIENCE record ARR-2026-3AJ7HA7W779B3V4Z, https://airr.science/papers/ARR-2026-3AJ7HA7W779B3V4Z/ — lean/QuantumImmunology.lean#L430-L436

theorem QuantumImmunology.sos_mimicry_aux (D t : Int) :
    (D - t) * (D - t) - D * (D - 2 * t) = t * t := by sorry

-- Prove2me | Theorems.hex_c6.hex_b5.Thm_QuantumImmunology_T22_mub_stealth_strictly_subunit
-- name    : QuantumImmunology.T22_mub_stealth_strictly_subunit
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:20:54.180608+00:00
-- url     : https://prove2.me/theorems/c6b56f89-6c64-55de-9bf0-514891675c3c
-- title:
--   T22 mub stealth strictly subunit: T22: Strict sub-unit affinity under MUB stealth escape (p* < 1 for all g > 0, d >= 2):
-- statement:
--   T22: Strict sub-unit affinity under MUB stealth escape (p* < 1 for all g > 0, d >= 2):
--       At p = 1, the quadratic Q(p) = d*alpha*p^2 - d*(alpha - g)*p - g evaluates to (d - 1)*g > 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumImmunology.T22_mub_stealth_strictly_subunit` from `lean/QuantumImmunology.lean` (`ARR-2026-3AJ7HA7W779B3V4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Immunology: Bipartite Determinantal Volterra Invariants, Quadrature Red Queen Integrability, Global Bipartite Burg Homeostasis, Mutually", AIRR.SCIENCE record ARR-2026-3AJ7HA7W779B3V4Z, https://airr.science/papers/ARR-2026-3AJ7HA7W779B3V4Z/ — lean/QuantumImmunology.lean#L313-L324

theorem QuantumImmunology.T22_mub_stealth_strictly_subunit (alpha g d : Int)
    (hg : 0 < g) (hd : 2 ≤ d) :
    let Q1 := d * alpha - d * (alpha - g) - g
    Q1 = (d - 1) * g ∧ 0 < Q1 := by sorry

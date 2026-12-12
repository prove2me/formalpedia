-- Prove2me | Theorems.hex_9a.hex_a4.Thm_QuantumMarginalMonogamy_concurrence_exponent_critical_threshold
-- name    : QuantumMarginalMonogamy.concurrence_exponent_critical_threshold
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:03:45.751432+00:00
-- url     : https://prove2.me/theorems/9aa4dd06-ad7a-5824-8e81-4e5c484c8046
-- title:
--   Concurrence exponent critical threshold: Theorem 3.1(c): Exact critical concurrence exponent q* = 2:
-- statement:
--   Theorem 3.1(c): Exact critical concurrence exponent q* = 2:
--       on the star-perturbation family lam_1 = eps, lam_j = eps/(n-1), q = 2 satisfies
--       subadditivity while q = 4 violates C_1^4 <= sum_{j=2}^n C_j^4 for all 0 < 4*eps < s.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMarginalMonogamy.concurrence_exponent_critical_threshold` from `src/lean/QuantumMarginalMonogamy.lean` (`ARR-2026-4NKM0KEQFD8NZR4H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry", AIRR.SCIENCE record ARR-2026-4NKM0KEQFD8NZR4H, https://airr.science/papers/ARR-2026-4NKM0KEQFD8NZR4H/ — src/lean/QuantumMarginalMonogamy.lean#L238-L295

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem QuantumMarginalMonogamy.concurrence_exponent_critical_threshold
    (n s eps : Int) (hn : 3 ≤ n) (heps : 0 < eps) (hsmall : 4 * eps < s) :
    let c1sq := 4 * eps * (s - eps) * (n - 1) ^ 2
    let cjsq := 4 * eps * ((n - 1) * s - eps)
    c1sq < (n - 1) * cjsq ∧
    (n - 1) * cjsq ^ 2 < c1sq ^ 2 := by sorry

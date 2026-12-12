-- Prove2me | Theorems.hex_9d.hex_49.Thm_QuantumMarginalMonogamy_dicke_state_concurrence_rationalization_and_monotone
-- name    : QuantumMarginalMonogamy.dicke_state_concurrence_rationalization_and_monotone
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:01:51.638499+00:00
-- url     : https://prove2.me/theorems/9d49b229-1ad2-5cd2-b507-7d85cc4a7492
-- title:
--   Dicke state concurrence rationalization and monotone: Theorem 3.1(d): Exact rationalized all-(n,k) Dicke concurrence identity and W_n maximizer
-- statement:
--   Theorem 3.1(d): Exact rationalized all-(n,k) Dicke concurrence identity and W_n maximizer
--       (valid for all n ≥ 2 and 1 ≤ k ≤ n - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMarginalMonogamy.dicke_state_concurrence_rationalization_and_monotone` from `src/lean/QuantumMarginalMonogamy.lean` (`ARR-2026-4NKM0KEQFD8NZR4H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry", AIRR.SCIENCE record ARR-2026-4NKM0KEQFD8NZR4H, https://airr.science/papers/ARR-2026-4NKM0KEQFD8NZR4H/ — src/lean/QuantumMarginalMonogamy.lean#L297-L322

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem QuantumMarginalMonogamy.dicke_state_concurrence_rationalization_and_monotone
    (n k r : Int) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (hr_nonneg : 0 ≤ r) (hr_sq : r ^ 2 = k * (n - k) * (k * (n - k) - (n - 1))) :
    let u := k * (n - k)
    u - (n - 1) = (k - 1) * (n - 1 - k) ∧
    n - 1 ≤ u ∧
    0 < u + r ∧
    (u - r) * (u + r) = u * (n - 1) ∧
    (k = 1 ∨ k = n - 1 ↔ u = n - 1) := by sorry

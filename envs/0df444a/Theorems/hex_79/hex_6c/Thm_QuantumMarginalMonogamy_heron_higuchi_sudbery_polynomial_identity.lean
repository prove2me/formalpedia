-- Prove2me | Theorems.hex_79.hex_6c.Thm_QuantumMarginalMonogamy_heron_higuchi_sudbery_polynomial_identity
-- name    : QuantumMarginalMonogamy.heron_higuchi_sudbery_polynomial_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:01:06.294907+00:00
-- url     : https://prove2.me/theorems/796cb9dc-2460-54b5-9d51-09517294afbc
-- title:
--   Heron higuchi sudbery polynomial identity: Theorem 2.1(c): Exact Heron–Higuchi–Sudbery four-facet algebraic identity
-- statement:
--   Theorem 2.1(c): Exact Heron–Higuchi–Sudbery four-facet algebraic identity.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMarginalMonogamy.heron_higuchi_sudbery_polynomial_identity` from `src/lean/QuantumMarginalMonogamy.lean` (`ARR-2026-4NKM0KEQFD8NZR4H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry", AIRR.SCIENCE record ARR-2026-4NKM0KEQFD8NZR4H, https://airr.science/papers/ARR-2026-4NKM0KEQFD8NZR4H/ — src/lean/QuantumMarginalMonogamy.lean#L78-L88

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem QuantumMarginalMonogamy.heron_higuchi_sudbery_polynomial_identity (s lA lB lC : Int) :
    let rA := s - 2 * lA
    let rB := s - 2 * lB
    let rC := s - 2 * lC
    let qA := 4 * lA * (s - lA)
    let qB := 4 * lB * (s - lB)
    let qC := 4 * lC * (s - lC)
    16 * (lA + lB - lC) * (lA + lC - lB) * (lB + lC - lA) * (2 * s - lA - lB - lC)
      = (qB + qC - qA) ^ 2 - 4 * (s * rA - rB * rC) ^ 2 := by sorry

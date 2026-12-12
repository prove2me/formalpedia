-- Prove2me | Theorems.hex_4b.hex_c1.Thm_QuantumMarginalMonogamy_three_qubit_acin_marginal_and_polygon_identities
-- name    : QuantumMarginalMonogamy.three_qubit_acin_marginal_and_polygon_identities
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:03:34.372253+00:00
-- url     : https://prove2.me/theorems/4bc120f3-6f11-59d6-99a0-d23acca946b1
-- title:
--   Three qubit acin marginal and polygon identities: Theorem 2.1(b): Exact Acín canonical marginal identities and universal linear-polygon ceiling
-- statement:
--   Theorem 2.1(b): Exact Acín canonical marginal identities and universal linear-polygon ceiling.
--       Note: only `c ≤ s` (corresponding to `cos φ ≤ 1`) is needed to guarantee `0 ≤ D`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMarginalMonogamy.three_qubit_acin_marginal_and_polygon_identities` from `src/lean/QuantumMarginalMonogamy.lean` (`ARR-2026-4NKM0KEQFD8NZR4H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry", AIRR.SCIENCE record ARR-2026-4NKM0KEQFD8NZR4H, https://airr.science/papers/ARR-2026-4NKM0KEQFD8NZR4H/ — src/lean/QuantumMarginalMonogamy.lean#L43-L76

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem QuantumMarginalMonogamy.three_qubit_acin_marginal_and_polygon_identities
    (l0 l1 l2 l3 l4 c s : Int)
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3) (hl4 : 0 ≤ l4)
    (hs : 0 < s) (hc_le : c ≤ s) :
    let D := s * (l1 * l4 - l2 * l3) ^ 2 + 2 * l1 * l2 * l3 * l4 * (s - c)
    let tau3 := 4 * s * l0 ^ 2 * l4 ^ 2
    let qA := 4 * s * l0 ^ 2 * (l2 ^ 2 + l3 ^ 2 + l4 ^ 2)
    let qB := 4 * s * l0 ^ 2 * (l3 ^ 2 + l4 ^ 2) + 4 * D
    let qC := 4 * s * l0 ^ 2 * (l2 ^ 2 + l4 ^ 2) + 4 * D
    qB + qC - qA = tau3 + 8 * D ∧
    qA + qC - qB = tau3 + 8 * s * l0 ^ 2 * l2 ^ 2 ∧
    qA + qB - qC = tau3 + 8 * s * l0 ^ 2 * l3 ^ 2 ∧
    0 ≤ D ∧ tau3 ≤ qB + qC - qA := by sorry

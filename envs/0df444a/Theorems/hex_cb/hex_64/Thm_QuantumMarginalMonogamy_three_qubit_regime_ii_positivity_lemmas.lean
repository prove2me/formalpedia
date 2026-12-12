-- Prove2me | Theorems.hex_cb.hex_64.Thm_QuantumMarginalMonogamy_three_qubit_regime_ii_positivity_lemmas
-- name    : QuantumMarginalMonogamy.three_qubit_regime_ii_positivity_lemmas
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:01:25.524461+00:00
-- url     : https://prove2.me/theorems/cb640e94-f60a-5fff-9e81-be0e9bb1e164
-- title:
--   Three qubit regime ii positivity lemmas: Theorem 2.1(e): Both Regime II positivity certificates (for squaring the discriminant and
-- statement:
--   Theorem 2.1(e): Both Regime II positivity certificates (for squaring the discriminant and
--       establishing 4uv >= (1+rA)^2 D at tau = H).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMarginalMonogamy.three_qubit_regime_ii_positivity_lemmas` from `src/lean/QuantumMarginalMonogamy.lean` (`ARR-2026-4NKM0KEQFD8NZR4H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry", AIRR.SCIENCE record ARR-2026-4NKM0KEQFD8NZR4H, https://airr.science/papers/ARR-2026-4NKM0KEQFD8NZR4H/ — src/lean/QuantumMarginalMonogamy.lean#L134-L192

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem QuantumMarginalMonogamy.three_qubit_regime_ii_positivity_lemmas
    (s rA rB rC tau H : Int)
    (hs : 0 < s) (hrA : 0 ≤ rA)
    (hreg2 : s * rA < rB * rC)
    (hL_nonneg : 0 ≤ s ^ 2 + rA ^ 2 - rB ^ 2 - rC ^ 2)
    (htau_le : tau ≤ s ^ 2 + rA ^ 2 - rB ^ 2 - rC ^ 2)
    (htau_lt2 : tau + (s ^ 2 + rA ^ 2 - rB ^ 2 - rC ^ 2) < 4 * s ^ 2)
    (hH_nonneg : 0 ≤ H)
    (hH_eq : H ^ 2 = (s ^ 2 + rA ^ 2 - rB ^ 2 - rC ^ 2) ^ 2 - 4 * (s * rA - rB * rC) ^ 2) :
    let qA := s ^ 2 - rA ^ 2
    let qB := s ^ 2 - rB ^ 2
    let qC := s ^ 2 - rC ^ 2
    let L := qB + qC - qA
    let u8 := qA + qC - qB - tau
    let v8 := qA + qB - qC - tau
    let D8 := L - tau
    let uH := qA + qC - qB - H
    let vH := qA + qB - qC - H
    let DH := L - H
    0 < 4 * u8 * v8 + 8 * qA * D8 - 16 * rA ^ 2 * tau ∧
    4 * uH * vH - 8 * s ^ 2 * DH = 8 * rA * (rA * (H + L) + 4 * s * (rB * rC - s * rA)) ∧
    0 ≤ 4 * uH * vH - 8 * s ^ 2 * DH := by sorry

-- Prove2me | Theorems.hex_8b.hex_d9.Thm_QuantumMarginalMonogamy_outerSepSum_nonneg
-- name    : QuantumMarginalMonogamy.outerSepSum_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:04:04.046151+00:00
-- url     : https://prove2.me/theorems/8bd91b36-80c9-5964-9718-312769c631cb
-- title:
--   Outer Sep Sum nonneg (ARR-2026-4NKM0KEQFD8NZR4H)
-- statement:
--   Formalized theorem `QuantumMarginalMonogamy.outerSepSum_nonneg` from **Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry** (`ARR-2026-4NKM0KEQFD8NZR4H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumMarginalMonogamy.lean` (`ARR-2026-4NKM0KEQFD8NZR4H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry", AIRR.SCIENCE record ARR-2026-4NKM0KEQFD8NZR4H, https://airr.science/papers/ARR-2026-4NKM0KEQFD8NZR4H/ — src/lean/QuantumMarginalMonogamy.lean#L642-L658

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem QuantumMarginalMonogamy.outerSepSum_nonneg
    (all xs : List (Int × Nat)) (overlapB asymAC : Nat → Nat → Int)
    (hall : ∀ e ∈ all, 0 ≤ e.1)
    (hxs : ∀ e ∈ xs, 0 ≤ e.1)
    (hB : ∀ i j, 0 ≤ overlapB i j)
    (hAC : ∀ i j, 0 ≤ asymAC i j) :
    0 ≤ outerSepSum all overlapB asymAC xs := by sorry

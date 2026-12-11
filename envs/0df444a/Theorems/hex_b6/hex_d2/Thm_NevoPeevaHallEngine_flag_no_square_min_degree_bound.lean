-- Prove2me | Theorems.hex_b6.hex_d2.Thm_NevoPeevaHallEngine_flag_no_square_min_degree_bound
-- name    : NevoPeevaHallEngine.flag_no_square_min_degree_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:51:54.825404+00:00
-- url     : https://prove2.me/theorems/b6d2cc32-8e8e-576f-83ab-34ad7de40ac2
-- title:
--   Flag no square min degree bound: Theorem 3.1a: Exact double-counting inequality for any vertex-minimal flag-no-square complex
-- statement:
--   Theorem 3.1a: Exact double-counting inequality for any vertex-minimal flag-no-square complex
--       with `H_2 ≠ 0`: minimum degree `d ≥ 5`, shortest non-bounding link cycle `ℓ ∈ [5, d]`, and
--       external complement `U = V \ N[v_0]` satisfy `U ≥ d` and `n = 1 + d + U ≥ 2d + 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NevoPeevaHallEngine.flag_no_square_min_degree_bound` from `lean/NevoPeevaHallEngine.lean` (`ARR-2026-2JG3PCPJ9X8Y9A8P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine", AIRR.SCIENCE record ARR-2026-2JG3PCPJ9X8Y9A8P, https://airr.science/papers/ARR-2026-2JG3PCPJ9X8Y9A8P/ (DOI: 10.5281/zenodo.24644608) — lean/NevoPeevaHallEngine.lean#L799-L824

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem NevoPeevaHallEngine.flag_no_square_min_degree_bound (d ℓ U : Nat)
    (hℓ5 : 5 ≤ ℓ) (hℓd : ℓ ≤ d)
    (hdc : 2 * U + (ℓ - 2) * (d - ℓ) + 3 * ℓ ≥ ℓ * d) :
    d ≤ U ∧ 2 * d + 1 ≤ 1 + d + U ∧ (6 ≤ d → 13 ≤ 1 + d + U) := by sorry

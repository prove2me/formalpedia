-- Prove2me | Theorems.hex_b9.hex_07.Thm_SeidelMatrixCore_conference_sf_multiplicity_sum
-- name    : SeidelMatrixCore.conference_sf_multiplicity_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T18:44:29.87762+00:00
-- url     : https://prove2.me/theorems/b907d31f-22b3-5b94-999f-525d2021b589
-- title:
--   Conference sf multiplicity sum: 4. Square-free conference graph (order q = 4k + 1 >= 5) and bordered C_{q+1} multiplicity sums
-- statement:
--   4. Square-free conference graph (order q = 4k + 1 >= 5) and bordered C_{q+1} multiplicity sums.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelMatrixCore.conference_sf_multiplicity_sum` from `src/lean/SeidelMatrixSNFCore.lean` (`ARR-2026-7X0PMES86C9BRRB1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Multipartite and Conference-Graph Laws, and", AIRR.SCIENCE record ARR-2026-7X0PMES86C9BRRB1, https://airr.science/papers/ARR-2026-7X0PMES86C9BRRB1/ â€” src/lean/SeidelMatrixSNFCore.lean#L39-L42

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem SeidelMatrixCore.conference_sf_multiplicity_sum (k : Nat) (hk : 1 ≤ k) :
    (4 * k + 1 + 1) / 2 + (4 * k + 1 - 3) / 2 + 1 = 4 * k + 1 := by sorry

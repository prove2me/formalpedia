-- Prove2me | Theorems.hex_49.hex_b2.Thm_SeidelMatrixCore_turan_seidel_multiplicity_sum
-- name    : SeidelMatrixCore.turan_seidel_multiplicity_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T18:43:45.442126+00:00
-- url     : https://prove2.me/theorems/49b2ddfa-18bf-58ae-8e66-58902a6ffc04
-- title:
--   Turan seidel multiplicity sum (ARR-2026-7X0PMES86C9BRRB1)
-- statement:
--   Formalized theorem `SeidelMatrixCore.turan_seidel_multiplicity_sum` from **Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Multipartite and Conference-Graph Laws, and Exact O_{Q(sqrt(-15))} Cycle and Wheel Classifications** (`ARR-2026-7X0PMES86C9BRRB1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SeidelMatrixSNFCore.lean` (`ARR-2026-7X0PMES86C9BRRB1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Multipartite and Conference-Graph Laws, and", AIRR.SCIENCE record ARR-2026-7X0PMES86C9BRRB1, https://airr.science/papers/ARR-2026-7X0PMES86C9BRRB1/ â€” src/lean/SeidelMatrixSNFCore.lean#L31-L37

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem SeidelMatrixCore.turan_seidel_multiplicity_sum (n m : Nat) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (n * m - n + 1) + (n - 2) + 1 = n * m := by sorry

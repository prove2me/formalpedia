-- Prove2me | Theorems.hex_c2.hex_11.Thm_SeidelMatrixCore_turan_seidel_chain
-- name    : SeidelMatrixCore.turan_seidel_chain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T18:42:58.10685+00:00
-- url     : https://prove2.me/theorems/c211444f-e447-5642-b94a-c889c17834b8
-- title:
--   Turan seidel chain: 3. Complete multipartite / Uniform Turan S(K_{m^n}) divisibility chain and multiplicity sum
-- statement:
--   3. Complete multipartite / Uniform Turan S(K_{m^n}) divisibility chain and multiplicity sum.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelMatrixCore.turan_seidel_chain` from `src/lean/SeidelMatrixSNFCore.lean` (`ARR-2026-7X0PMES86C9BRRB1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Multipartite and Conference-Graph Laws, and", AIRR.SCIENCE record ARR-2026-7X0PMES86C9BRRB1, https://airr.science/papers/ARR-2026-7X0PMES86C9BRRB1/ â€” src/lean/SeidelMatrixSNFCore.lean#L26-L29

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem SeidelMatrixCore.turan_seidel_chain (n m : Nat) :
    (2 * m - 1) ∣ (2 * m - 1) * ((n - 2) * m + 1) := by sorry

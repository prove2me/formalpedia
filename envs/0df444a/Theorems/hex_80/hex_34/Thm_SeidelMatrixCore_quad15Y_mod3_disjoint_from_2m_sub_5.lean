-- Prove2me | Theorems.hex_80.hex_34.Thm_SeidelMatrixCore_quad15Y_mod3_disjoint_from_2m_sub_5
-- name    : SeidelMatrixCore.quad15Y_mod3_disjoint_from_2m_sub_5
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T18:59:44.566331+00:00
-- url     : https://prove2.me/theorems/80340d38-2440-579b-adce-df3d5fdc7361
-- title:
--   Quad15 Y mod3 disjoint from 2m sub 5 (ARR-2026-7X0PMES86C9BRRB1)
-- statement:
--   Formalized theorem `SeidelMatrixCore.quad15Y_mod3_disjoint_from_2m_sub_5` from **Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Multipartite and Conference-Graph Laws, and Exact O_{Q(sqrt(-15))} Cycle and Wheel Classifications** (`ARR-2026-7X0PMES86C9BRRB1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SeidelMatrixSNFCore.lean` (`ARR-2026-7X0PMES86C9BRRB1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Multipartite and Conference-Graph Laws, and", AIRR.SCIENCE record ARR-2026-7X0PMES86C9BRRB1, https://airr.science/papers/ARR-2026-7X0PMES86C9BRRB1/ â€” src/lean/SeidelMatrixSNFCore.lean#L102-L105

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem SeidelMatrixCore.quad15Y_mod3_disjoint_from_2m_sub_5 (m : Nat) (h3 : (2 * m + 1) % 3 = 0) :
    quad15Y m % 3 ≠ 0 := by sorry

-- Prove2me | Theorems.hex_5c.hex_8e.Thm_SeidelMatrixCore_wheel_seidel_chain_2
-- name    : SeidelMatrixCore.wheel_seidel_chain_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T18:57:25.125795+00:00
-- url     : https://prove2.me/theorems/5c8e9c90-3d09-59dc-9847-be4f07115b25
-- title:
--   Wheel seidel chain 2 (ARR-2026-7X0PMES86C9BRRB1)
-- statement:
--   Formalized theorem `SeidelMatrixCore.wheel_seidel_chain_2` from **Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Multipartite and Conference-Graph Laws, and Exact O_{Q(sqrt(-15))} Cycle and Wheel Classifications** (`ARR-2026-7X0PMES86C9BRRB1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SeidelMatrixSNFCore.lean` (`ARR-2026-7X0PMES86C9BRRB1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Multipartite and Conference-Graph Laws, and", AIRR.SCIENCE record ARR-2026-7X0PMES86C9BRRB1, https://airr.science/papers/ARR-2026-7X0PMES86C9BRRB1/ â€” src/lean/SeidelMatrixSNFCore.lean#L164-L170

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem SeidelMatrixCore.wheel_seidel_chain_2 (n y c : Nat) :
    y ∣ (c * n * y) / Nat.gcd n y := by sorry

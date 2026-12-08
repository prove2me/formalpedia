-- Prove2me | Theorems.hex_b9.hex_f4.Thm_SeidelMatrixCore_cycle_odd_chain_2
-- name    : SeidelMatrixCore.cycle_odd_chain_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T18:49:40.035011+00:00
-- url     : https://prove2.me/theorems/b9f4d4f3-0209-55a0-816a-59e35f498d51
-- title:
--   Cycle odd chain 2 (ARR-2026-7X0PMES86C9BRRB1)
-- statement:
--   Formalized theorem `SeidelMatrixCore.cycle_odd_chain_2` from **Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Multipartite and Conference-Graph Laws, and Exact O_{Q(sqrt(-15))} Cycle and Wheel Classifications** (`ARR-2026-7X0PMES86C9BRRB1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SeidelMatrixSNFCore.lean` (`ARR-2026-7X0PMES86C9BRRB1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Multipartite and Conference-Graph Laws, and", AIRR.SCIENCE record ARR-2026-7X0PMES86C9BRRB1, https://airr.science/papers/ARR-2026-7X0PMES86C9BRRB1/ â€” src/lean/SeidelMatrixSNFCore.lean#L112-L118

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem SeidelMatrixCore.cycle_odd_chain_2 (d z f : Nat) (hd : d ∣ f) :
    z ∣ (f * z) / Nat.gcd d z := by sorry

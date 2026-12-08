-- Prove2me | Theorems.hex_a6.hex_4a.Thm_SeidelMatrixCore_quad15Z_odd
-- name    : SeidelMatrixCore.quad15Z_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T18:59:35.839244+00:00
-- url     : https://prove2.me/theorems/a64a813e-20a5-5325-a656-461c879c683a
-- title:
--   Quad15 Z odd: 7. Every odd-cycle companion z_k (k >= 0) is odd (explaining why F_2-parity of S(C_{2k+1})
-- statement:
--   7. Every odd-cycle companion z_k (k >= 0) is odd (explaining why F_2-parity of S(C_{2k+1})
--       places the unique factor of 2 strictly into s_n = (2k - 4) * |z_k|).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelMatrixCore.quad15Z_odd` from `src/lean/SeidelMatrixSNFCore.lean` (`ARR-2026-7X0PMES86C9BRRB1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Multipartite and Conference-Graph Laws, and", AIRR.SCIENCE record ARR-2026-7X0PMES86C9BRRB1, https://airr.science/papers/ARR-2026-7X0PMES86C9BRRB1/ â€” src/lean/SeidelMatrixSNFCore.lean#L80-L86

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem SeidelMatrixCore.quad15Z_odd (k : Nat) :
    quad15Z k % 2 = 1 := by sorry

-- Prove2me | Theorems.hex_76.hex_39.Thm_HadamardSylvesterPaleySNFCore_t03_block_rank_balance
-- name    : HadamardSylvesterPaleySNFCore.t03_block_rank_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:53:30.630512+00:00
-- url     : https://prove2.me/theorems/76396f05-1703-5d4e-ba1d-0fc15e55f268
-- title:
--   T03 block rank balance (ARR-2026-6HKYF8VKHX9RN8YB)
-- statement:
--   Formalized theorem `HadamardSylvesterPaleySNFCore.t03_block_rank_balance` from **Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation** (`ARR-2026-6HKYF8VKHX9RN8YB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HadamardSylvesterPaleySNFCore.lean` (`ARR-2026-6HKYF8VKHX9RN8YB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation", AIRR.SCIENCE record ARR-2026-6HKYF8VKHX9RN8YB, https://airr.science/papers/ARR-2026-6HKYF8VKHX9RN8YB/ — src/lean/HadamardSylvesterPaleySNFCore.lean#L36-L38

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem HadamardSylvesterPaleySNFCore.t03_block_rank_balance (n : Nat) (hn : 1 ≤ n) :
    (n + 1) + (n - 1) = 2 * n := by sorry

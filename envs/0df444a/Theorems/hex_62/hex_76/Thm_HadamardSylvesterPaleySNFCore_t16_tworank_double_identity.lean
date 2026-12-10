-- Prove2me | Theorems.hex_62.hex_76.Thm_HadamardSylvesterPaleySNFCore_t16_tworank_double_identity
-- name    : HadamardSylvesterPaleySNFCore.t16_tworank_double_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:55:02.51462+00:00
-- url     : https://prove2.me/theorems/6276e8b6-80bf-517e-b64a-d50e846dcf7d
-- title:
--   T16 tworank double identity (ARR-2026-6HKYF8VKHX9RN8YB)
-- statement:
--   Formalized theorem `HadamardSylvesterPaleySNFCore.t16_tworank_double_identity` from **Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation** (`ARR-2026-6HKYF8VKHX9RN8YB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HadamardSylvesterPaleySNFCore.lean` (`ARR-2026-6HKYF8VKHX9RN8YB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation", AIRR.SCIENCE record ARR-2026-6HKYF8VKHX9RN8YB, https://airr.science/papers/ARR-2026-6HKYF8VKHX9RN8YB/ — src/lean/HadamardSylvesterPaleySNFCore.lean#L78-L81

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem HadamardSylvesterPaleySNFCore.t16_tworank_double_identity (r n : Nat) (hr : r ≤ 2 * n) :
    2 * r + 2 * (2 * n - r) = hadGraphOrder n := by sorry

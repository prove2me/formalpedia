-- Prove2me | Theorems.hex_c5.hex_1c.Thm_HadamardSylvesterPaleySNFCore_t14_pal20_rank_checks
-- name    : HadamardSylvesterPaleySNFCore.t14_pal20_rank_checks
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:54:45.69608+00:00
-- url     : https://prove2.me/theorems/c51c8924-1b79-5967-bc46-9f2df249e4c7
-- title:
--   T14 pal20 rank checks (ARR-2026-6HKYF8VKHX9RN8YB)
-- statement:
--   Formalized theorem `HadamardSylvesterPaleySNFCore.t14_pal20_rank_checks` from **Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation** (`ARR-2026-6HKYF8VKHX9RN8YB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HadamardSylvesterPaleySNFCore.lean` (`ARR-2026-6HKYF8VKHX9RN8YB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation", AIRR.SCIENCE record ARR-2026-6HKYF8VKHX9RN8YB, https://airr.science/papers/ARR-2026-6HKYF8VKHX9RN8YB/ — src/lean/HadamardSylvesterPaleySNFCore.lean#L72-L73

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem HadamardSylvesterPaleySNFCore.t14_pal20_rank_checks :
    hadAdjRank 20 = 42 ∧ hadDistRankGe8 20 = 41 ∧ hadDistNullGe8 20 = 39 := by sorry

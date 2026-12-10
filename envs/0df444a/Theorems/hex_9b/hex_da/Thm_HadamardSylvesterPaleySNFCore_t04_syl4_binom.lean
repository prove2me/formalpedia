-- Prove2me | Theorems.hex_9b.hex_da.Thm_HadamardSylvesterPaleySNFCore_t04_syl4_binom
-- name    : HadamardSylvesterPaleySNFCore.t04_syl4_binom
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:53:41.203612+00:00
-- url     : https://prove2.me/theorems/9bda8331-8f92-5013-82ec-275f946ce9d4
-- title:
--   T04 syl4 binom (ARR-2026-6HKYF8VKHX9RN8YB)
-- statement:
--   Formalized theorem `HadamardSylvesterPaleySNFCore.t04_syl4_binom` from **Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation** (`ARR-2026-6HKYF8VKHX9RN8YB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HadamardSylvesterPaleySNFCore.lean` (`ARR-2026-6HKYF8VKHX9RN8YB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation", AIRR.SCIENCE record ARR-2026-6HKYF8VKHX9RN8YB, https://airr.science/papers/ARR-2026-6HKYF8VKHX9RN8YB/ — src/lean/HadamardSylvesterPaleySNFCore.lean#L40-L41

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem HadamardSylvesterPaleySNFCore.t04_syl4_binom :
    binom 2 0 + binom 2 1 + binom 2 2 = 4 := by sorry

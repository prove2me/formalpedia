-- Prove2me | Theorems.hex_83.hex_90.Thm_HadamardSylvesterPaleySNFCore_t05_syl8_binom
-- name    : HadamardSylvesterPaleySNFCore.t05_syl8_binom
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:53:50.130768+00:00
-- url     : https://prove2.me/theorems/83909fe3-74d0-5c64-8c47-368d21139b01
-- title:
--   T05 syl8 binom (ARR-2026-6HKYF8VKHX9RN8YB)
-- statement:
--   Formalized theorem `HadamardSylvesterPaleySNFCore.t05_syl8_binom` from **Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation** (`ARR-2026-6HKYF8VKHX9RN8YB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HadamardSylvesterPaleySNFCore.lean` (`ARR-2026-6HKYF8VKHX9RN8YB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation", AIRR.SCIENCE record ARR-2026-6HKYF8VKHX9RN8YB, https://airr.science/papers/ARR-2026-6HKYF8VKHX9RN8YB/ — src/lean/HadamardSylvesterPaleySNFCore.lean#L43-L44

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem HadamardSylvesterPaleySNFCore.t05_syl8_binom :
    binom 3 0 + binom 3 1 + binom 3 2 + binom 3 3 = 8 := by sorry

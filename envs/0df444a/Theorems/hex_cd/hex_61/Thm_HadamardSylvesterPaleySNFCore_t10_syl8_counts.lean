-- Prove2me | Theorems.hex_cd.hex_61.Thm_HadamardSylvesterPaleySNFCore_t10_syl8_counts
-- name    : HadamardSylvesterPaleySNFCore.t10_syl8_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:54:19.830594+00:00
-- url     : https://prove2.me/theorems/cd615ef2-7063-5996-9164-4375e078c21a
-- title:
--   T10 syl8 counts (ARR-2026-6HKYF8VKHX9RN8YB)
-- statement:
--   Formalized theorem `HadamardSylvesterPaleySNFCore.t10_syl8_counts` from **Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation** (`ARR-2026-6HKYF8VKHX9RN8YB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HadamardSylvesterPaleySNFCore.lean` (`ARR-2026-6HKYF8VKHX9RN8YB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation", AIRR.SCIENCE record ARR-2026-6HKYF8VKHX9RN8YB, https://airr.science/papers/ARR-2026-6HKYF8VKHX9RN8YB/ — src/lean/HadamardSylvesterPaleySNFCore.lean#L58-L59

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem HadamardSylvesterPaleySNFCore.t10_syl8_counts :
    (10 + 6 + 2 + 14 : Nat) = hadGraphOrder 8 ∧ (2 + 12 + 2 + 1 + 15 : Nat) = hadGraphOrder 8 := by sorry

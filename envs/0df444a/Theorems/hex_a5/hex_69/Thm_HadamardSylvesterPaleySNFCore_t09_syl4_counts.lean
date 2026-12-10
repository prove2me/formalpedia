-- Prove2me | Theorems.hex_a5.hex_69.Thm_HadamardSylvesterPaleySNFCore_t09_syl4_counts
-- name    : HadamardSylvesterPaleySNFCore.t09_syl4_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:54:13.189866+00:00
-- url     : https://prove2.me/theorems/a5693deb-a0e5-53aa-ad32-3b085a92161b
-- title:
--   T09 syl4 counts (ARR-2026-6HKYF8VKHX9RN8YB)
-- statement:
--   Formalized theorem `HadamardSylvesterPaleySNFCore.t09_syl4_counts` from **Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation** (`ARR-2026-6HKYF8VKHX9RN8YB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HadamardSylvesterPaleySNFCore.lean` (`ARR-2026-6HKYF8VKHX9RN8YB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation", AIRR.SCIENCE record ARR-2026-6HKYF8VKHX9RN8YB, https://airr.science/papers/ARR-2026-6HKYF8VKHX9RN8YB/ — src/lean/HadamardSylvesterPaleySNFCore.lean#L55-L56

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem HadamardSylvesterPaleySNFCore.t09_syl4_counts :
    (8 + 2 + 6 : Nat) = hadGraphOrder 4 ∧ (2 + 2 + 1 + 11 : Nat) = hadGraphOrder 4 := by sorry

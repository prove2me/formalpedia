-- Prove2me | Theorems.hex_56.hex_f1.Thm_ForgottenOrderV2_tetrahedral_S4_orbit_counts
-- name    : ForgottenOrderV2.tetrahedral_S4_orbit_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:29:35.482808+00:00
-- url     : https://prove2.me/theorems/56f1b4b8-8aa2-5449-9527-0da83601184b
-- title:
--   Tetrahedral S4 orbit counts: Proposition 6.1: All 24 permutations produce `{±4X, ±4Y, ±4Z}`, each with multiplicity 4
-- statement:
--   Proposition 6.1: All 24 permutations produce `{±4X, ±4Y, ±4Z}`, each with multiplicity 4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ForgottenOrderV2.tetrahedral_S4_orbit_counts` from `lean/ForgottenOrderV2.lean` (`ARR-2026-1PT4297HNX9T4RBD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Costs and Exact Semigroups from Forgotten Quantum Order", AIRR.SCIENCE record ARR-2026-1PT4297HNX9T4RBD, https://airr.science/papers/ARR-2026-1PT4297HNX9T4RBD/ — lean/ForgottenOrderV2.lean#L314-L325

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem ForgottenOrderV2.tetrahedral_S4_orbit_counts :
    let hs := allPerms4.map holonomyBloch
    allPerms4.length = 24 ∧
    allPerms4.Nodup ∧
    countVec ⟨4, 0, 0⟩ hs = 4 ∧
    countVec ⟨-4, 0, 0⟩ hs = 4 ∧
    countVec ⟨0, 4, 0⟩ hs = 4 ∧
    countVec ⟨0, -4, 0⟩ hs = 4 ∧
    countVec ⟨0, 0, 4⟩ hs = 4 ∧
    countVec ⟨0, 0, -4⟩ hs = 4 := by sorry

-- Prove2me | Theorems.hex_b2.hex_77.Thm_SurrealSumMission_not_shift_invariant
-- name    : SurrealSumMission_not_shift_invariant
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:06:37.905861+00:00
-- url     : https://prove2.me/theorems/b277c00e-e31c-5ade-b566-3e979eaecf94
-- title:
--   No summation operator is shift invariant
-- statement:
--   No summation operator is invariant under deleting the first term of a sequence: it is not the case that $S(f\circ\mathrm{succ})=S(f)$ for every family $f$. The argument uses only the unit-singleton axiom and additivity; it uses no assumption on the value of $S$ on the constant-one family.
-- source:
--   Formalization derived from the surreal_ai/SurrealSum Lean project and the Conway/Gonshor cut construction.

import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_6f.hex_d6.Def_SurrealSumMission_SurrealLike
import Definitions.hex_93.hex_dd.Def_SurrealSumMission_Cut
import Definitions.hex_ec.hex_92.Def_SurrealSumMission_SumOp

open scoped BigOperators

variable (F : Type*) [SurrealSumMission_SurrealLike F]

theorem SurrealSumMission_not_shift_invariant (S : SurrealSumMission_SumOp F) :
    ¬ ∀ f : ℕ → F, S.S (fun n => f (n + 1)) = S.S f := by sorry

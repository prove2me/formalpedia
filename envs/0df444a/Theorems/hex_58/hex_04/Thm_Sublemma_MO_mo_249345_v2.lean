-- Prove2me | Theorems.hex_58.hex_04.Thm_Sublemma_MO_mo_249345_v2
-- name    : Sublemma.MO.mo_249345_v2
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:54:05.433547+00:00
-- url     : https://prove2.me/theorems/5804e5c9-98fe-5fe3-a085-ba9d359db445
-- title:
--   Makespan and squared load for six jobs on three machines
-- statement:
--   Assign jobs of sizes $13,9,9,6,6,6$ to three machines. Show that the minimum possible maximum load is $18$, that some assignment minimizing the sum of squared loads has maximum load $19$, and that every such minimizer has maximum load at most $19$.
-- source:
--   https://mathoverflow.net/questions/249345

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic
import Definitions.hex_83.hex_9f.Def_Sublemma_Defs_mo_249345

set_option autoImplicit false

open Sublemma.Defs.mo_249345

namespace Sublemma.MO
theorem mo_249345_v2 : (∃ σ, makespan σ = 18) ∧ (∀ σ, 18 ≤ makespan σ) ∧
    ∃ σ, (∀ τ, sumsq σ ≤ sumsq τ) ∧ makespan σ = 19 ∧
      ∀ τ, sumsq τ = sumsq σ → makespan τ ≤ 19 := by sorry
end Sublemma.MO

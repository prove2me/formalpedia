-- Prove2me | Theorems.hex_53.hex_f5.Thm_Sublemma_MO_mo_249345
-- name    : Sublemma.MO.mo_249345
-- status  : Open
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:17.295677+00:00
-- url     : https://prove2.me/theorems/53f54faf-106c-5c53-ae11-7c023a127924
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

set_option autoImplicit false

def xs : Fin 6 → ℕ := ![13, 9, 9, 6, 6, 6]

def load (σ : Fin 6 → Fin 3) (j : Fin 3) : ℕ := ∑ i, if σ i = j then xs i else 0

def makespan (σ : Fin 6 → Fin 3) : ℕ := Finset.univ.sup (load σ)

def sumsq (σ : Fin 6 → Fin 3) : ℕ := ∑ j, load σ j ^ 2

namespace Sublemma.MO
theorem mo_249345 : (∃ σ, makespan σ = 18) ∧ (∀ σ, 18 ≤ makespan σ) ∧
    ∃ σ, (∀ τ, sumsq σ ≤ sumsq τ) ∧ makespan σ = 19 ∧
      ∀ τ, sumsq τ = sumsq σ → makespan τ ≤ 19 := by sorry
end Sublemma.MO

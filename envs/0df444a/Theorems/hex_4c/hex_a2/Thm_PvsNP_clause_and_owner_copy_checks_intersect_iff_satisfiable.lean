-- Prove2me | Theorems.hex_4c.hex_a2.Thm_PvsNP_clause_and_owner_copy_checks_intersect_iff_satisfiable
-- name    : PvsNP.clause_and_owner_copy_checks_intersect_iff_satisfiable
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T18:39:01.907477+00:00
-- url     : https://prove2.me/theorems/4ca26adf-86a6-5205-b02a-fc90b7c999e5
-- title:
--   Clause and consistency checks intersect exactly on satisfiable formulas
-- statement:
--   A clause-local check views each literal occurrence as a separate Boolean input. An owner-consistency check requires equal bits for occurrences of the same original variable. A common accepting assignment exists exactly when the original formula is satisfiable.
-- source:
--   Literal-occurrence factorization for intersecting clause-ordered and variable-ordered Boolean programs.

import Mathlib

theorem PvsNP.clause_and_owner_copy_checks_intersect_iff_satisfiable {Occ Var Clause : Type} (owner : Occ → Var) (literals : Clause → List (Occ × Bool)) :
    (∃ assignment : Var → Bool,
      ∀ c, ∃ lit ∈ literals c, assignment (owner lit.1) = lit.2) ↔
    (∃ copy : Occ → Bool,
      (∀ c, ∃ lit ∈ literals c, copy lit.1 = lit.2) ∧
      (∀ i j, owner i = owner j → copy i = copy j)) := by sorry

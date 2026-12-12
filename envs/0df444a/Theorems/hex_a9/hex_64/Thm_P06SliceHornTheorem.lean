-- Prove2me | Theorems.hex_a9.hex_64.Thm_P06SliceHornTheorem
-- name    : P06SliceHornTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-12T19:10:40.306288+00:00
-- url     : https://prove2.me/theorems/a964d449-d77d-5668-8a10-5f75144ce5c0
-- title:
--   Exact slice-wise renamable Horn backdoor size $r$ versus IPS degree one
-- statement:
--   For every $r\ge 1$, the conjunction of the four sign patterns on each of $r$ disjoint pairs is unsatisfiable. A set is a strong backdoor to renamable Horn, allowing a different renaming on every assignment to that set, if and only if it hits each pair. Its minimum size is $r$. Nevertheless the exact minimum ordinary total degree of an IPS refutation, allowing nonlinear use of the clause and Boolean slots, is one.
-- source:
--   P06, independently renamed Horn slices, 12 December 2026, 16:55 UTC: the disjoint four-clause obstruction.

import Definitions.hex_fa.hex_7c.Def_P06SliceHorn

theorem P06SliceHornTheorem : ∀ r : ℕ, 0 < r →
    (¬ ∃ v : P06SliceHorn.Var r → Bool, ∀ c, P06SliceHorn.Holds v c) ∧
    (∀ S : Finset (P06SliceHorn.Var r), P06SliceHorn.Backdoor S ↔
      ∀ i : Fin r, (i,false) ∈ S ∨ (i,true) ∈ S) ∧
    IsLeast {d | ∃ S : Finset (P06SliceHorn.Var r), P06SliceHorn.Backdoor S ∧ S.card = d} r ∧
    IsLeast {d | P06SliceHorn.Refutes r d} 1 := by sorry

-- Prove2me | Theorems.hex_a0.hex_bf.Thm_NullConeOccupation_finite_cost_sublevel
-- name    : NullConeOccupation.finite_cost_sublevel
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T00:59:21.402927+00:00
-- url     : https://prove2.me/theorems/a0bfee09-b23a-49a1-9e33-ecde430f8ce8
-- title:
--   Finite occupation configurations below an energy cutoff
-- statement:
--   Suppose each mode costs at least $c>0$ and only finitely many modes cost at most $E$. Then finitely many finitely supported bosonic occupation configurations have total cost at most $E$. The ambient set of modes may be infinite.
-- source:
--   Shared counting step in Edwin Rosero’s radiative calculation, Theorem 6.2, and Ric Fulop’s finite occupation model, https://github.com/ricfulop/fuzzy-null-cone-gravity/blob/49de5fa7956dad447414c95726f53d5a2597136a/paper.tex. This is the finite-sublevel lemma; the concrete frequency law and any entropy asymptotic require further arguments. https://doi.org/10.5281/zenodo.24607081

import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Archimedean

theorem NullConeOccupation.finite_cost_sublevel {ι : Type*} (freq : ι → ℝ) (E c : ℝ) (hc : 0 < c)
    (floor : ∀ i, c ≤ freq i) (modes : Finite {i : ι // freq i ≤ E}) :
    Finite {n : ι →₀ ℕ // n.sum (fun i k => (k : ℝ) * freq i) ≤ E} := by sorry

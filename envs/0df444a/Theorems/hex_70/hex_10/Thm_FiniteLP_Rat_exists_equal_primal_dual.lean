-- Prove2me | Theorems.hex_70.hex_10.Thm_FiniteLP_Rat_exists_equal_primal_dual
-- name    : FiniteLP.Rat.exists_equal_primal_dual
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:54:10.234247+00:00
-- url     : https://prove2.me/theorems/701095cf-07c6-4fc8-8acf-ee68b7bbe76a
-- title:
--   Rat: exists equal primal dual
-- statement:
--   **Strong duality for the finite rational packing LP.**  If the incidence
--   matrix is nonnegative and every item uses some resource with coefficient at
--   least `1`, then a feasible packing and a feasible cover of equal value exist.
--   In particular both are optimal, by `FiniteLP.weak_duality`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/StrongDuality.lean#L81-L248
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/StrongDuality.lean#L81-L248

module
public import Definitions.hex_26.hex_4c.Def_ErdosPaperI_RationalLP
public import Definitions.hex_90.hex_36.Def_ErdosPaperI_RationalFarkas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_ff.hex_5d.Def_ErdosPaperI_StrongDuality
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open FiniteLP FiniteLP.Rat
universe u v
variable {Item : Type u} {Resource : Type v}
variable [Fintype Item] [Fintype Resource] [DecidableEq Item] [DecidableEq Resource]

theorem FiniteLP.Rat.exists_equal_primal_dual
    (incidence : Item → Resource → ℚ) (gain : Item → ℚ)
    (hnonneg : ∀ i e, 0 ≤ incidence i e)
    (hcover : ∀ i, ∃ e, 1 ≤ incidence i e) :
    ∃ p : PrimalFeasible incidence, ∃ d : DualFeasible incidence gain,
      primalValue gain p = dualValue d := by sorry

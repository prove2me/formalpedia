-- Prove2me | Theorems.hex_9b.hex_ab.Thm_FiniteLP_Rat_farkas
-- name    : FiniteLP.Rat.farkas
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:28:16.657367+00:00
-- url     : https://prove2.me/theorems/9babd1a2-7a97-5731-a106-42e786dc6e84
-- title:
--   Rat: farkas
-- statement:
--   **Farkas' lemma over `ℚ`** for variables indexed by an arbitrary finite
--   type: a finite rational system either has a rational solution or a
--   nonnegative rational certificate of infeasibility.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalFarkas.lean#L304-L320
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalFarkas.lean#L304-L320

module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Lift
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Set
public import Mathlib.Algebra.Order.Field.Rat
public import Definitions.hex_90.hex_36.Def_ErdosPaperI_RationalFarkas
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open FiniteLP FiniteLP.Rat
universe u v
variable {J : Type u} {N : Type v}

theorem FiniteLP.Rat.farkas {J : Type u} {N : Type v} [Fintype J] [Fintype N] (M : J → N → ℚ) (b : J → ℚ) :
    (∃ x : N → ℚ, Sat M b x) ∨ (∃ y : J → ℚ, Cert M b y) := by sorry

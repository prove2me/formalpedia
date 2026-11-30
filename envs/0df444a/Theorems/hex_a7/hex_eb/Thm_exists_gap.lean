-- Prove2me | Theorems.hex_a7.hex_eb.Thm_exists_gap
-- name    : exists_gap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:15:16.244016+00:00
-- url     : https://prove2.me/theorems/a7eb948b-146c-58bd-b04d-5a791af59f7a
-- title:
--   exists gap: exists gap
-- statement:
--   A finite family of reals has a positive gap between distinct values.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3978-L3991
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3978-L3991

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem exists_gap {ι : Type*} [Fintype ι] (ν : ι → ℝ) :
    ∃ g > 0, ∀ i j, ν i ≠ ν j → g ≤ |ν i - ν j| := by sorry

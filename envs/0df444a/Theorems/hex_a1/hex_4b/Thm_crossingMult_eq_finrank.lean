-- Prove2me | Theorems.hex_a1.hex_4b.Thm_crossingMult_eq_finrank
-- name    : crossingMult_eq_finrank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:30:57.658526+00:00
-- url     : https://prove2.me/theorems/a14b533a-c9ba-5505-a6bf-8a6e29324c16
-- title:
--   crossing Mult eq finrank: crossing Mult eq finrank
-- statement:
--   The crossing multiplicity is the dimension of the (finite-dimensional) eigenspace.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6177-L6184
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6177-L6184

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]

theorem crossingMult_eq_finrank {U : ℝ → E →L[ℂ] E} {α t : ℝ}
    [FiniteDimensional ℂ (LinearMap.ker
      ((U t - exp (α * I) • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E))] :
    crossingMult U α t = (finrank ℂ (LinearMap.ker
      ((U t - exp (α * I) • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E)) : ℕ∞) := by sorry

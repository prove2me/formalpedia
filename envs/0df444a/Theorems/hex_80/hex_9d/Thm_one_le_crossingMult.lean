-- Prove2me | Theorems.hex_80.hex_9d.Thm_one_le_crossingMult
-- name    : one_le_crossingMult
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:07.418128+00:00
-- url     : https://prove2.me/theorems/809df899-1cad-5b0e-8cfa-45150a91e7f0
-- title:
--   one le crossing Mult: one le crossing Mult
-- statement:
--   A time at which `e^{iα}` is an eigenvalue has crossing multiplicity at least one.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7139-L7151
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7139-L7151

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]

theorem one_le_crossingMult {U : ℝ → E →L[ℂ] E} {α t : ℝ} {x : E} (hx : x ≠ 0)
    (hUx : U t x = exp (α * I) • x) : 1 ≤ crossingMult U α t := by sorry

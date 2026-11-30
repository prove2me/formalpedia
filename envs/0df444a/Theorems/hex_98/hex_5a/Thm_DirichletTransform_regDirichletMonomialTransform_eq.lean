-- Prove2me | Theorems.hex_98.hex_5a.Thm_DirichletTransform_regDirichletMonomialTransform_eq
-- name    : DirichletTransform.regDirichletMonomialTransform_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:56:35.192239+00:00
-- url     : https://prove2.me/theorems/985acff9-01ff-53e2-b8c2-376821c586ab
-- title:
--   Dirichlet Transform: reg Dirichlet Monomial Transform eq
-- statement:
--   The explicit Pochhammer--Gamma formula for the regularized transform of a monomial.
--   This theorem exposes the useful formula while keeping the shorthand `mvPochhammer` local to
--   this file.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Polynomial.lean#L40-L44
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Polynomial.lean#L40-L44

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regDirichletMonomialTransform_eq (m : ι → ℕ) (b : ι → ℂ) :
    regDirichletMonomialTransform m b =
      (∏ i, (ascPochhammer ℂ (m i)).eval (b i)) *
        (Gamma (∑ i, (b i + m i : ℂ)))⁻¹ := by sorry

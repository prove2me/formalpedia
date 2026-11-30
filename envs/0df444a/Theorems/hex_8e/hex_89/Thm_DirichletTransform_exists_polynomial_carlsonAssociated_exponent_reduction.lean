-- Prove2me | Theorems.hex_8e.hex_89.Thm_DirichletTransform_exists_polynomial_carlsonAssociated_exponent_reduction
-- name    : DirichletTransform.exists_polynomial_carlsonAssociated_exponent_reduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:31.173436+00:00
-- url     : https://prove2.me/theorems/8e89b692-2d6d-5f08-a8cf-07d24265094a
-- title:
--   Dirichlet Transform: exists polynomial carlson Associated exponent reduction
-- statement:
--   Denominator-cleared exponent reduction. The identity holds on the whole variable
--   domain, including the zero set of the denominator polynomial.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Associated/ExponentReduction.lean#L50-L155
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Associated/ExponentReduction.lean#L50-L155

module
public import Definitions.hex_2c.hex_1d.Def_Carlson_Associated_LinearDependence
public import Definitions.hex_b9.hex_b3.Def_Carlson_Associated_Shift
public import Definitions.hex_3f.hex_97.Def_Carlson_R_AssociatedRecurrence
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_f9.hex_0f.Def_Carlson_R_Associated_ExponentReduction
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.exists_polynomial_carlsonAssociated_exponent_reduction
    (t : ℂ) (b : ι → ℂ) (n : ℤ)
    (hb : b ∈ mvBetaConvergent)
    (ht : IsCarlsonGammaRegular (1 - t))
    (hct : IsCarlsonGammaRegular ((∑ i, b i) + t - Fintype.card ι + 2)) :
    ∃ d : MvPolynomial ι ℂ, d ≠ 0 ∧
      ∃ p : Fin (Fintype.card ι) → MvPolynomial ι ℂ,
        ∀ z ∈ carlsonRVariableDomain,
          d.eval z * carlsonRIntegral (t + n) b z =
            ∑ j, (p j).eval z * carlsonRIntegral (t - (j : ℕ)) b z := by sorry

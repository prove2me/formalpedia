-- Prove2me | Theorems.hex_bc.hex_86.Thm_DirichletTransform_exists_polynomial_regCarlsonRContinued_option_neg_nat
-- name    : DirichletTransform.exists_polynomial_regCarlsonRContinued_option_neg_nat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:44:34.128888+00:00
-- url     : https://prove2.me/theorems/bc86cae3-afce-440a-b15d-36159b38469a
-- title:
--   Dirichlet Transform: exists polynomial reg Carlson RContinued option neg nat
-- statement:
--   A nonpositive integral parameter can be removed with polynomial coefficients,
--   uniformly in the nodes. This is the raising-and-deletion step in Theorems 8.5-1
--   and 8.5-3, on the entire regularized parameter domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/IntegerParameters.lean#L42-L91
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/IntegerParameters.lean#L42-L91

module
public import Definitions.hex_26.hex_76.Def_Carlson_R_ZeroParameter
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_2d.hex_05.Def_Dirichlet_Average_ContinuedRelations
public import Definitions.hex_69.hex_cc.Def_Carlson_R_EulerTransform
public import Definitions.hex_09.hex_25.Def_Carlson_R_IntegerParameters
set_option autoImplicit true
@[expose] public section
open Complex Polynomial ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem DirichletTransform.exists_polynomial_regCarlsonRContinued_option_neg_nat (N : ℕ) (t : ℂ)
    {b : Option ι → ℂ} (hb : b none = -(N : ℂ)) :
    ∃ p : Fin (N + 1) → ℂ[X], ∀ (z : Option ι → ℂ) (hz : z ∈ carlsonRVariableDomain),
      regCarlsonRContinued t z hz b =
        ∑ j, (p j).eval (z none) *
          regCarlsonRContinued (t - (j : ℕ)) (z ∘ some)
            (fun i => hz (some i)) (b ∘ some) := by sorry

-- Prove2me | Theorems.hex_a0.hex_df.Thm_DirichletTransform_regCarlsonLContinued_eq_addDirichletUnit
-- name    : DirichletTransform.regCarlsonLContinued_eq_addDirichletUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:49:25.315617+00:00
-- url     : https://prove2.me/theorems/a0dfa0dc-a938-5996-b7ec-2408eb47bff6
-- title:
--   Dirichlet Transform: reg Carlson LContinued eq add Dirichlet Unit
-- statement:
--   Equation (3.4), with parameters raised instead of lowered. The two R-terms
--   are essential: L is not homogeneous in the exponent-dependent coefficients.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Relations.lean#L57-L77
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Relations.lean#L57-L77

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_69.hex_cc.Def_Carlson_R_EulerTransform
public import Definitions.hex_f0.hex_fe.Def_Carlson_L_Relations
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonLContinued_eq_addDirichletUnit (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) (i : ι) :
    regCarlsonLContinued t z hz b =
      ((∑ j, b j) + t) * regCarlsonLContinued t z hz (addDirichletUnit b i) -
        t * z i * regCarlsonLContinued (t - 1) z hz (addDirichletUnit b i) +
        regCarlsonRContinued t z hz (addDirichletUnit b i) -
        z i * regCarlsonRContinued (t - 1) z hz (addDirichletUnit b i) := by sorry

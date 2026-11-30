-- Prove2me | Theorems.hex_7a.hex_25.Thm_DirichletTransform_regCarlsonLContinued_smul_of_pos
-- name    : DirichletTransform.regCarlsonLContinued_smul_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:11:36.767388+00:00
-- url     : https://prove2.me/theorems/7a258251-36f1-5f55-9f96-7d29280abb6e
-- title:
--   Dirichlet Transform: reg Carlson LContinued smul of pos
-- statement:
--   Equation (2.5) for every complex Dirichlet parameter after regularization.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Properties.lean#L138-L151
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Properties.lean#L138-L151

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_d4.hex_f8.Def_Carlson_Aggregation
public import Definitions.hex_26.hex_76.Def_Carlson_R_ZeroParameter
public import Definitions.hex_e7.hex_10.Def_Carlson_L_Properties
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonLContinued_smul_of_pos (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) {a : ℝ} (ha : 0 < a) :
    regCarlsonLContinued t (fun i => (a : ℂ) * z i)
        (carlsonRVariableDomain_smul_pos hz ha) b =
      (a : ℂ) ^ t *
        (regCarlsonLContinued t z hz b + regCarlsonRContinued t z hz b * log (a : ℂ)) := by sorry

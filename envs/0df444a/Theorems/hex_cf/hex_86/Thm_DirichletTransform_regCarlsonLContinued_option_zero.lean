-- Prove2me | Theorems.hex_cf.hex_86.Thm_DirichletTransform_regCarlsonLContinued_option_zero
-- name    : DirichletTransform.regCarlsonLContinued_option_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:09:20.779021+00:00
-- url     : https://prove2.me/theorems/cf861ce9-4f3a-5f02-ad21-de6ccf071572
-- title:
--   Dirichlet Transform: reg Carlson LContinued option zero
-- statement:
--   Equation (2.3): a zero parameter and its node can be deleted. The remaining
--   index type is nonempty, as in the existing R-deletion theorem used here.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Properties.lean#L40-L48
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Properties.lean#L40-L48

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

theorem DirichletTransform.regCarlsonLContinued_option_zero [Nonempty ι] (t : ℂ)
    {b : Option ι → ℂ} (hb : b none = 0)
    {z : Option ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonLContinued t z hz b =
      regCarlsonLContinued t (z ∘ some) (fun i => hz (some i)) (b ∘ some) := by sorry

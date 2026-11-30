-- Prove2me | Theorems.hex_cc.hex_ca.Thm_DirichletTransform_regCarlsonLIntegral_smul_of_pos
-- name    : DirichletTransform.regCarlsonLIntegral_smul_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:11:14.987056+00:00
-- url     : https://prove2.me/theorems/ccca3527-43c2-59fa-b26e-2e46f5e93f13
-- title:
--   Dirichlet Transform: reg Carlson LIntegral smul of pos
-- statement:
--   Equation (2.5) for the native integral, including the logarithmic correction.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Properties.lean#L121-L135
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Properties.lean#L121-L135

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

theorem DirichletTransform.regCarlsonLIntegral_smul_of_pos (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain)
    {a : ℝ} (ha : 0 < a) :
    regCarlsonLIntegral t b (fun i => (a : ℂ) * z i) =
      (a : ℂ) ^ t * (regCarlsonLIntegral t b z + regCarlsonRIntegral t b z * log (a : ℂ)) := by sorry

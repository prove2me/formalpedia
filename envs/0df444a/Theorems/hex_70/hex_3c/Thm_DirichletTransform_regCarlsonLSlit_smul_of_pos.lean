-- Prove2me | Theorems.hex_70.hex_3c.Thm_DirichletTransform_regCarlsonLSlit_smul_of_pos
-- name    : DirichletTransform.regCarlsonLSlit_smul_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:37:48.248384+00:00
-- url     : https://prove2.me/theorems/703c5b0c-9db0-5597-ac1d-7aa3980b580b
-- title:
--   Dirichlet Transform: reg Carlson LSlit smul of pos
-- statement:
--   Equation (2.5) on slit-plane nodes: scaling contributes the logarithmic R-term.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitProperties.lean#L116-L138
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitProperties.lean#L116-L138

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_e7.hex_10.Def_Carlson_L_Properties
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_53.hex_c9.Def_Carlson_L_SlitProperties
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonLSlit_smul_of_pos (t : ℂ) (b : ι → ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRSlitDomain) {a : ℝ} (ha : 0 < a) :
    regCarlsonLSlit t b (fun i => (a : ℂ) * z i) =
      (a : ℂ) ^ t * (regCarlsonLSlit t b z + regCarlsonRSlit t b z * log (a : ℂ)) := by sorry

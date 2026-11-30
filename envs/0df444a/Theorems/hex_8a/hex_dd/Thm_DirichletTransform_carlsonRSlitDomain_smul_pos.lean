-- Prove2me | Theorems.hex_8a.hex_dd.Thm_DirichletTransform_carlsonRSlitDomain_smul_pos
-- name    : DirichletTransform.carlsonRSlitDomain_smul_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:18:30.482408+00:00
-- url     : https://prove2.me/theorems/8addba69-f84d-42f6-9575-0da49a8818e8
-- title:
--   Dirichlet Transform: carlson RSlit Domain smul pos
-- statement:
--   Positive real scaling preserves the principal-branch node domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitProperties.lean#L108-L113
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitProperties.lean#L108-L113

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
omit [Fintype ι]

theorem DirichletTransform.carlsonRSlitDomain_smul_pos {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain)
    {a : ℝ} (ha : 0 < a) : (fun i => (a : ℂ) * z i) ∈ carlsonRSlitDomain := by sorry

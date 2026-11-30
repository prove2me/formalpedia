-- Prove2me | Theorems.hex_a8.hex_e0.Thm_DirichletTransform_regCarlsonLSlit_const
-- name    : DirichletTransform.regCarlsonLSlit_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:16:43.265197+00:00
-- url     : https://prove2.me/theorems/a8e0886e-bae3-4559-bce7-d4bcfc255ea0
-- title:
--   Dirichlet Transform: reg Carlson LSlit const
-- statement:
--   Coincident slit-plane nodes give the elementary power-logarithm kernel.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitProperties.lean#L79-L93
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitProperties.lean#L79-L93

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

theorem DirichletTransform.regCarlsonLSlit_const (t w : ℂ) (hw : w ∈ slitPlane) (b : ι → ℂ) :
    regCarlsonLSlit t b (fun _ => w) = (w ^ t * log w) / Gamma (∑ i, b i) := by sorry

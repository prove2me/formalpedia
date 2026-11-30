-- Prove2me | Theorems.hex_c7.hex_7f.Thm_DirichletTransform_regCarlsonSSeries_add_const
-- name    : DirichletTransform.regCarlsonSSeries_add_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:01:47.420929+00:00
-- url     : https://prove2.me/theorems/c77fd062-36e4-5457-8e4e-5230a72a1d54
-- title:
--   Dirichlet Transform: reg Carlson SSeries add const
-- statement:
--   Translation of all variables for Carlson's analytically continued `S` function.  This
--   global identity follows from the native integral identity and uniqueness of continuation in
--   the Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Properties.lean#L38-L53
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Properties.lean#L38-L53

module
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Definitions.hex_7f.hex_8b.Def_Carlson_S_Properties
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonSSeries_add_const (z b : ι → ℂ) (a : ℂ) :
    regCarlsonSSeries (fun i => z i + a) b = exp a * regCarlsonSSeries z b := by sorry

-- Prove2me | Theorems.hex_81.hex_85.Thm_DirichletTransform_starConvex_one_carlsonRSlitDomain
-- name    : DirichletTransform.starConvex_one_carlsonRSlitDomain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:08:49.579278+00:00
-- url     : https://prove2.me/theorems/81854861-3023-5a37-9bf7-bc6a4d9aaba6
-- title:
--   Dirichlet Transform: star Convex one carlson RSlit Domain
-- statement:
--   The Dirichlet Transform construction uses the star Convex one carlson RSlit Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitPlane.lean#L39-L42
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitPlane.lean#L39-L42

module
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
public import Mathlib.Analysis.Complex.Convex
public import Definitions.hex_5b.hex_af.Def_Carlson_R_SlitPlane
set_option autoImplicit true
@[expose] public section
open Complex
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem DirichletTransform.starConvex_one_carlsonRSlitDomain :
    StarConvex ℝ (fun _ : ι => (1 : ℂ)) carlsonRSlitDomain := by sorry

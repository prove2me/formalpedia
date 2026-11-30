-- Prove2me | Theorems.hex_96.hex_56.Thm_DirichletTransform_hasDerivAt_carlsonLKernel
-- name    : DirichletTransform.hasDerivAt_carlsonLKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:11:27.763789+00:00
-- url     : https://prove2.me/theorems/9656903e-2313-5cb0-893c-b727278a8d8f
-- title:
--   Dirichlet Transform: has Deriv At carlson LKernel
-- statement:
--   Differentiating the kernel lowers the exponent and adds a power kernel.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Deriv.lean#L38-L49
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Deriv.lean#L38-L49

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.hasDerivAt_carlsonLKernel (t : ℂ) {w : ℂ} (hw : w ∈ slitPlane) :
    HasDerivAt (carlsonLKernel t)
      (t * carlsonLKernel (t - 1) w + w ^ (t - 1)) w := by sorry

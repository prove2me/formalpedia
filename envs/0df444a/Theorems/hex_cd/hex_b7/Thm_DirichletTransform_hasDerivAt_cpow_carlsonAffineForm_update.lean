-- Prove2me | Theorems.hex_cd.hex_b7.Thm_DirichletTransform_hasDerivAt_cpow_carlsonAffineForm_update
-- name    : DirichletTransform.hasDerivAt_cpow_carlsonAffineForm_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:17:16.500117+00:00
-- url     : https://prove2.me/theorems/cdb7486e-0f63-491f-986d-17c0e3fab206
-- title:
--   Dirichlet Transform: has Deriv At cpow carlson Affine Form update
-- statement:
--   The coordinate derivative of Carlson's power kernel.  This is the pointwise form of
--   Relation 5.9-6, equation (9).
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Deriv.lean#L48-L55
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Deriv.lean#L48-L55

module
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.hasDerivAt_cpow_carlsonAffineForm_update (t : ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) {u : ι → ℝ}
    (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) (i : ι) :
    HasDerivAt (fun w ↦ carlsonAffineForm (Function.update z i w) u ^ t)
      ((u i : ℂ) * (t * carlsonAffineForm z u ^ (t - 1))) (z i) := by sorry

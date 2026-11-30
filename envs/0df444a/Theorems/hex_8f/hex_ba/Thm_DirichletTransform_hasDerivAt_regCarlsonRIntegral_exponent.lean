-- Prove2me | Theorems.hex_8f.hex_ba.Thm_DirichletTransform_hasDerivAt_regCarlsonRIntegral_exponent
-- name    : DirichletTransform.hasDerivAt_regCarlsonRIntegral_exponent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:33:26.553894+00:00
-- url     : https://prove2.me/theorems/8fba68f8-805d-4c25-8f04-cf9564a76e21
-- title:
--   Dirichlet Transform: has Deriv At reg Carlson RIntegral exponent
-- statement:
--   Differentiation in the exponent inserts the logarithm of the affine form into
--   the regularized Dirichlet integral.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Exponent.lean#L26-L80
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Exponent.lean#L26-L80

module
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.hasDerivAt_regCarlsonRIntegral_exponent (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    HasDerivAt (fun s ↦ regCarlsonRIntegral s b z)
      (regDirichletIntegral b
        (fun u ↦ carlsonAffineForm z u ^ t * log (carlsonAffineForm z u))) t := by sorry

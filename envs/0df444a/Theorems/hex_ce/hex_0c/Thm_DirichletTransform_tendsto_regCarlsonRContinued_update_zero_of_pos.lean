-- Prove2me | Theorems.hex_ce.hex_0c.Thm_DirichletTransform_tendsto_regCarlsonRContinued_update_zero_of_pos
-- name    : DirichletTransform.tendsto_regCarlsonRContinued_update_zero_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:39.911145+00:00
-- url     : https://prove2.me/theorems/ce0cfe15-f536-57a5-89f6-b277916f5bc1
-- title:
--   Dirichlet Transform: tendsto reg Carlson RContinued update zero of pos
-- statement:
--   The small-variable limit for the continued R-function with unrestricted
--   individual Dirichlet parameters. The approach can be any filter in the right
--   half-plane; no narrower angular sector is needed. The positive endpoint-exponent
--   hypotheses are still required here.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SmallVariable.lean#L290-L326
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SmallVariable.lean#L290-L326

module
public import Definitions.hex_8b.hex_39.Def_Carlson_R_IntegralEvaluation
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_fa.hex_02.Def_Carlson_R_SmallVariable
set_option autoImplicit true
@[expose] public section
open Complex Filter ProbabilityTheory MeasureTheory
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.tendsto_regCarlsonRContinued_update_zero_of_pos
    (i : ι) {a a' : ℂ} {b z : ι → ℂ}
    (ha : 0 < a.re) (ha' : 0 < a'.re)
    (ha'i : 0 < (a' - b i).re) (hsum : a + a' = ∑ j, b j)
    (hz : z ∈ carlsonRVariableDomain)
    {E : Type*} {l : Filter E} {w : E → ℂ}
    (hw : ∀ x, 0 < (w x).re) (hlim : Tendsto w l (𝓝 0)) :
    Tendsto (fun x => regCarlsonRContinued (-a) (Function.update z i (w x))
      (carlsonRVariableDomain_update hz i (hw x)) b) l
      (𝓝 (Gamma (a' - b i) / Gamma a' *
        regCarlsonRContinued (-a) (eraseCarlsonVariable i z)
          (fun j => hz j) (eraseCarlsonParameter i b))) := by sorry

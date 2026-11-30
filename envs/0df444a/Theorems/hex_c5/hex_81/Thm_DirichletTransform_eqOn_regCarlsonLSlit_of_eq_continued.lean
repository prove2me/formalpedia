-- Prove2me | Theorems.hex_c5.hex_81.Thm_DirichletTransform_eqOn_regCarlsonLSlit_of_eq_continued
-- name    : DirichletTransform.eqOn_regCarlsonLSlit_of_eq_continued
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:29:45.315314+00:00
-- url     : https://prove2.me/theorems/c581c001-44e7-44d6-b901-38515c656715
-- title:
--   Dirichlet Transform: eq On reg Carlson LSlit of eq continued
-- statement:
--   The continuation is uniquely determined by its right-half-plane values.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitContinuation.lean#L127-L132
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitContinuation.lean#L127-L132

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.eqOn_regCarlsonLSlit_of_eq_continued {t : ℂ} {b : ι → ℂ} {F : (ι → ℂ) → ℂ}
    (hF : AnalyticOnNhd ℂ F carlsonRSlitDomain)
    (heq : ∀ z (hz : z ∈ carlsonRVariableDomain), F z = regCarlsonLContinued t z hz b) :
    EqOn F (regCarlsonLSlit t b) carlsonRSlitDomain := by sorry

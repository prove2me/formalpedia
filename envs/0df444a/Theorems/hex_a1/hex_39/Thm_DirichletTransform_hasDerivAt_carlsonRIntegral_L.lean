-- Prove2me | Theorems.hex_a1.hex_39.Thm_DirichletTransform_hasDerivAt_carlsonRIntegral_L
-- name    : DirichletTransform.hasDerivAt_carlsonRIntegral_L
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:35.361284+00:00
-- url     : https://prove2.me/theorems/a139ab46-aaea-5206-a152-cef87ba6b427
-- title:
--   Dirichlet Transform: has Deriv At carlson RIntegral L
-- statement:
--   The Dirichlet Transform construction uses the has Deriv At carlson RIntegral L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Basic.lean#L46-L49
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Basic.lean#L46-L49

module
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.hasDerivAt_carlsonRIntegral_L (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    HasDerivAt (fun s => carlsonRIntegral s b z) (carlsonLIntegral t b z) t := by sorry

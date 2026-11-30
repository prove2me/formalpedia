-- Prove2me | Theorems.hex_55.hex_b1.Thm_DirichletTransform_regCarlsonLContinued_unique
-- name    : DirichletTransform.regCarlsonLContinued_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:17:53.272575+00:00
-- url     : https://prove2.me/theorems/55b1388c-5938-4caa-80ab-5a39bbc22c78
-- title:
--   Dirichlet Transform: reg Carlson LContinued unique
-- statement:
--   The one-node case of Carlson's definition, with its regularizing Gamma factor.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Properties.lean#L103-L110
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Properties.lean#L103-L110

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_d4.hex_f8.Def_Carlson_Aggregation
public import Definitions.hex_26.hex_76.Def_Carlson_R_ZeroParameter
public import Definitions.hex_e7.hex_10.Def_Carlson_L_Properties
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonLContinued_unique [Unique ι] (t : ℂ) (b z : ι → ℂ)
    (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonLContinued t z hz b =
      (z default ^ t * log (z default)) / Gamma (b default) := by sorry

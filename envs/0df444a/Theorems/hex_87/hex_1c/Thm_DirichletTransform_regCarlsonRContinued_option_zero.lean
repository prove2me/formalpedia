-- Prove2me | Theorems.hex_87.hex_1c.Thm_DirichletTransform_regCarlsonRContinued_option_zero
-- name    : DirichletTransform.regCarlsonRContinued_option_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:36:31.983908+00:00
-- url     : https://prove2.me/theorems/871c1d76-1327-5529-a1b5-85f13a237694
-- title:
--   Dirichlet Transform: reg Carlson RContinued option zero
-- statement:
--   Carlson's zero-parameter deletion for the general continued R-function.
--   The exponent and remaining Dirichlet parameters are arbitrary complex numbers.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/ZeroParameter.lean#L62-L70
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/ZeroParameter.lean#L62-L70

module
public import Definitions.hex_78.hex_5c.Def_Carlson_ZeroParameter
public import Definitions.hex_26.hex_76.Def_Carlson_R_ZeroParameter
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonRContinued_option_zero [Nonempty ι] (t : ℂ)
    {b : Option ι → ℂ} (hb : b none = 0)
    {z : Option ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonRContinued t z hz b =
      regCarlsonRContinued t (z ∘ some) (fun i => hz (some i)) (b ∘ some) := by sorry

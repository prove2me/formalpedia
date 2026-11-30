-- Prove2me | Theorems.hex_50.hex_97.Thm_SeveralComplexVariables_polydiscCauchyCoeffWithRadii_const
-- name    : SeveralComplexVariables.polydiscCauchyCoeffWithRadii_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:17:43.116229+00:00
-- url     : https://prove2.me/theorems/5097e0db-873e-5a37-883a-196c32571ace
-- title:
--   Several Complex Variables: polydisc Cauchy Coeff With Radii const
-- statement:
--   Separate-radius coefficients recover the original equal-radius coefficients.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L60-L62
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L60-L62

module
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem SeveralComplexVariables.polydiscCauchyCoeffWithRadii_const (f : (Fin d → ℂ) → E) (c : Fin d → ℂ)
    (R : ℝ) (m : Fin d → ℕ) :
    polydiscCauchyCoeffWithRadii f c (fun _ => R) m = polydiscCauchyCoeff f c R m := by sorry

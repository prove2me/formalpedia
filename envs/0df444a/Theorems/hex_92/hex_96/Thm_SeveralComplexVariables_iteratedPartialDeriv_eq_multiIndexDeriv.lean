-- Prove2me | Theorems.hex_92.hex_96.Thm_SeveralComplexVariables_iteratedPartialDeriv_eq_multiIndexDeriv
-- name    : SeveralComplexVariables.iteratedPartialDeriv_eq_multiIndexDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:17:54.90441+00:00
-- url     : https://prove2.me/theorems/92968422-76f4-4289-b51d-33f9239eae30
-- title:
--   Several Complex Variables: iterated Partial Deriv eq multi Index Deriv
-- statement:
--   The mixed derivative can be computed in any order with the prescribed multiplicities.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L293-L299
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L293-L299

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
variable [CompleteSpace E]

theorem SeveralComplexVariables.iteratedPartialDeriv_eq_multiIndexDeriv {U : Set (Fin d → ℂ)}
    {f : (Fin d → ℂ) → E} (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U)
    {z : Fin d → ℂ} (hz : z ∈ U) {is : List (Fin d)} {m : Fin d → ℕ}
    (hm : ∀ i, is.count i = m i) : iteratedPartialDeriv is f z = multiIndexDeriv m f z := by sorry

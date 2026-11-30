-- Prove2me | Theorems.hex_6c.hex_22.Thm_SeveralComplexVariables_norm_polydiscCauchyCoeffWithRadii_le
-- name    : SeveralComplexVariables.norm_polydiscCauchyCoeffWithRadii_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:04.779945+00:00
-- url     : https://prove2.me/theorems/6c226894-3e71-4861-a825-2cec72e81095
-- title:
--   Several Complex Variables: norm polydisc Cauchy Coeff With Radii le
-- statement:
--   Cauchy's multi-index coefficient estimate with one radius for each coordinate.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L94-L123
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L94-L123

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

theorem SeveralComplexVariables.norm_polydiscCauchyCoeffWithRadii_le {f : (Fin d → ℂ) → E}
    {c : Fin d → ℂ} {R : Fin d → ℝ} {M : ℝ} (hR : ∀ i, 0 < R i)
    (hM : ∀ z ∈ closedPolydiscWithRadii c R, ‖f z‖ ≤ M) (m : Fin d → ℕ) :
    ‖polydiscCauchyCoeffWithRadii f c R m‖ ≤ M * ∏ i, (R i)⁻¹ ^ m i := by sorry

-- Prove2me | Theorems.hex_95.hex_70.Thm_SeveralComplexVariables_norm_polydiscCauchyCoeff_le
-- name    : SeveralComplexVariables.norm_polydiscCauchyCoeff_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:05:21.190609+00:00
-- url     : https://prove2.me/theorems/9570427a-782e-42ec-9d44-07e42ff203af
-- title:
--   Several Complex Variables: norm polydisc Cauchy Coeff le
-- statement:
--   Cauchy's coefficient estimate for the multi-index coefficients of a bounded function on a
--   closed polydisc.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchySeries.lean#L171-L204
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchySeries.lean#L171-L204

module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]

theorem SeveralComplexVariables.norm_polydiscCauchyCoeff_le {d : ℕ} {f : (Fin d → ℂ) → E}
    {c : Fin d → ℂ} {R M : ℝ} (hR : 0 < R)
    (hM : ∀ z ∈ closedPolydisc c R, ‖f z‖ ≤ M) (m : Fin d → ℕ) :
    ‖polydiscCauchyCoeff f c R m‖ ≤ M * R⁻¹ ^ (∑ i, m i) := by sorry

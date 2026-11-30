-- Prove2me | Theorems.hex_7e.hex_91.Thm_SeveralComplexVariables_norm_partialDeriv_le
-- name    : SeveralComplexVariables.norm_partialDeriv_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:07:10.509052+00:00
-- url     : https://prove2.me/theorems/7e9128d0-a01b-4580-b64f-7ba5206b283c
-- title:
--   Several Complex Variables: norm partial Deriv le
-- statement:
--   A bound on a closed sup-norm ball controls every coordinate derivative at its center.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyEstimates.lean#L47-L56
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyEstimates.lean#L47-L56

module
public import Mathlib.Analysis.Complex.Liouville
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
set_option autoImplicit true
@[expose] public section
public section
open Complex Function Metric Set
open scoped Classical
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem SeveralComplexVariables.norm_partialDeriv_le {U : Set (ι → ℂ)} {f : (ι → ℂ) → F}
    (hf : AnalyticOnNhd ℂ f U) {z : ι → ℂ} (i : ι) {r M : ℝ} (hr : 0 < r)
    (hball : closedBall z r ⊆ U) (hM : ∀ w ∈ closedBall z r, ‖f w‖ ≤ M) :
    ‖partialDeriv i f z‖ ≤ M / r := by sorry

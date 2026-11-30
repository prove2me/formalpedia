-- Prove2me | Theorems.hex_98.hex_c5.Thm_SeveralComplexVariables_polydiscCauchySeries_diag_eq_iteratedFDeriv
-- name    : SeveralComplexVariables.polydiscCauchySeries_diag_eq_iteratedFDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:12:47.253075+00:00
-- url     : https://prove2.me/theorems/98c56a67-fb8e-5ae7-96da-67403f47bf56
-- title:
--   Several Complex Variables: polydisc Cauchy Series diag eq iterated FDeriv
-- statement:
--   On the diagonal, the Cauchy series is the usual Taylor series of iterated Fréchet
--   derivatives. This uses Mathlib's general coefficient theorem, not a new derivative theory.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchySeries.lean#L628-L638
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchySeries.lean#L628-L638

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

theorem SeveralComplexVariables.polydiscCauchySeries_diag_eq_iteratedFDeriv {d : ℕ}
    {f : (Fin d → ℂ) → E} {c : Fin d → ℂ} {R M : ℝ} (hR : 0 < R)
    (hfc : ContinuousOn f (closedPolydisc c R))
    (hfa : ∀ z ∈ closedPolydisc c R, ∀ i,
      AnalyticAt ℂ (fun x => f (update z i x)) (z i))
    (hM : ∀ z ∈ closedPolydisc c R, ‖f z‖ ≤ M) (n : ℕ) (v : Fin d → ℂ) :
    polydiscCauchySeries f c R n (fun _ => v) =
      (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f c (fun _ => v) := by sorry

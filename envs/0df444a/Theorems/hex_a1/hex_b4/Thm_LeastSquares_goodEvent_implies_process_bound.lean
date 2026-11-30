-- Prove2me | Theorems.hex_a1.hex_b4.Thm_LeastSquares_goodEvent_implies_process_bound
-- name    : LeastSquares.goodEvent_implies_process_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:58:27.247669+00:00
-- url     : https://prove2.me/theorems/a1b4f924-88a0-576d-b344-ce29d71a13a8
-- title:
--   Least Squares: good Event implies process bound
-- statement:
--   On the good event, the empirical process is bounded for all g with ‖g‖_n ≥ √(tδ*)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/MasterErrorBound.lean#L863-L870
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/MasterErrorBound.lean#L863-L870

import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.goodEvent_implies_process_bound {n : ℕ} {σ t δ_star : ℝ}
    {H : Set (X → ℝ)} {x : Fin n → X} {w : Fin n → ℝ}
    (hw : w ∈ goodEvent n σ H t δ_star x)
    (g : X → ℝ) (hg : g ∈ empiricalOuterRegion n H (Real.sqrt (t * δ_star)) x) :
    |σ / n * ∑ i, w i * g (x i)| < 2 * empiricalNorm n (fun i => g (x i)) * Real.sqrt (t * δ_star) := by sorry

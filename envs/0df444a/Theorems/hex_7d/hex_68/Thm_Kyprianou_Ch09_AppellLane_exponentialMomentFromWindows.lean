-- Prove2me | Theorems.hex_7d.hex_68.Thm_Kyprianou_Ch09_AppellLane_exponentialMomentFromWindows
-- name    : Kyprianou.Ch09.AppellLane.exponentialMomentFromWindows
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T03:04:29.313616+00:00
-- url     : https://prove2.me/theorems/7d680352-3aed-5f02-bea1-5aa76af855bf
-- title:
--   Moment at the actual clock from unit windows
-- statement:
--   Use the measurable path observer, stationary shift laws and the geometric clock count to transfer a unit-window moment to the observed maximum.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators

/-- The probabilistic reduction from the unit-window moment and geometric
clock count to the actual Chapter 9 observed maximum. -/

theorem Kyprianou.Ch09.AppellLane.exponentialMomentFromWindows {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (X : ℝ≥0 → Ω → ℝ) (hXm : ∀ t : ℝ≥0, Measurable (X t))
    (hZero : X 0 = fun _ => 0)
    (hCad : ∀ᵐ w ∂P, ProbabilityTheory.IsCadlag (fun t => X t w))
    (e : E → WithTop ℝ≥0)
    (hy : AEMeasurable (Kyprianou.Ch09.B1.expMaximum X e) (P.prod ν)) (heTop : ∀ᵐ u ∂ν, e u ≠ ⊤)
    (K : E → ℕ) (hK : AEMeasurable K ν)
    (hcover : ∀ᵐ u ∂ν, e u ≤ (((K u + 1 : ℕ) : ℝ≥0) : WithTop ℝ≥0))
    (n : ℕ) (hn : 1 ≤ n)
    (hCount : (∫⁻ m, ENNReal.ofReal (((m : ℝ)+1)^n) ∂(ν.map K)) < ⊤)
    (G : (ℝ≥0 → ℝ) × WithTop ℝ≥0 → ℝ) (hG : Measurable G)
    (hGgeom : ∀ f : ℝ≥0 → ℝ, f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t : ℝ≥0, BddAbove (f '' Iic t)) →
      ∀ t : ℝ≥0, G (f,(t : WithTop ℝ≥0)) = sSup (f '' Iic t))
    (hUnit : Integrable (fun w => (Kyprianou.Ch09.B1.pathSupAt X (1 : WithTop ℝ≥0) w)^n) P)
    (hShift : ∀ k : ℕ, P.map (fun w s => X ((k : ℝ≥0)+s) w - X k w) =
      P.map (fun w s => X s w))
    (windowBound : ∀ (f : ℝ≥0 → ℝ) (B : ℕ → ℝ), (∀ k, 0 ≤ B k) →
      (∀ k : ℕ, ∀ s : ℝ≥0, s ≤ 1 → f ((k : ℝ≥0)+s) - f k ≤ B k) →
      ∀ N : ℕ, sSup (f '' Iic (N : ℝ≥0)) ≤ f 0 + ∑ k ∈ Finset.range N, B k)
    (windowMoment : ∀ (μ : Measure ℕ) [SFinite μ]
      (Z : Ω × ℕ → ℝ), Measurable Z → (∀ p, 0 ≤ Z p) →
      ∀ (H : ℕ → Ω → ℝ) (C : ℝ), 0 ≤ C →
        (∀ k, ∀ᵐ w ∂P, 0 ≤ H k w) →
        (∀ k, Integrable (fun w => H k w ^ n) P) →
        (∀ k, (∫ w, H k w ^ n ∂P) ≤ C) →
        (∀ m : ℕ, ∀ᵐ w ∂P, Z (w,m) ≤ ∑ k ∈ Finset.range (m+1), H k w) →
        ((∫⁻ m, ENNReal.ofReal (((m : ℝ)+1)^n) ∂μ) < ⊤) →
        Integrable (fun p => Z p ^ n) (P.prod μ)) :
    Integrable (fun p => Kyprianou.Ch09.B1.expMaximum X e p ^ n) (P.prod ν) := by sorry

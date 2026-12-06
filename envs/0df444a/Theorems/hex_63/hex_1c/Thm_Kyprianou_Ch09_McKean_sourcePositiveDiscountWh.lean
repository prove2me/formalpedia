-- Prove2me | Theorems.hex_63.hex_1c.Thm_Kyprianou_Ch09_McKean_sourcePositiveDiscountWh
-- name    : Kyprianou.Ch09.McKean.sourcePositiveDiscountWh
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T05:53:09.314538+00:00
-- url     : https://prove2.me/theorems/631c09f7-d228-523c-80ac-112cb005dd17
-- title:
--   Actual positive-discount McKean infimum transform
-- statement:
--   Transport the observed infimum transform and extend it analytically across the positive root, using its derivative at the removable point.
-- source:
--   Kyprianou (2006), Chapter 9.

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Moments.MGFAnalytic


open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal

open Set Filter
open scoped Topology
set_option autoImplicit false

/-- Continue the pole-free infimum transform identity from the
strict subroot interval; differentiating at its vanishing factor
gives the removable critical moment. -/

theorem Kyprianou.Ch09.McKean.sourcePositiveDiscountWh {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (F F' : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q φ : ℝ)
    (hX : SourceModel P X F) (he : AEMeasurable e ν) (hDomain : McKeanDomain P ν X q e)
    (A : AvramDividend.Classical.SpectrallyNegativeLevy P F')
    (hA : ∀ᵐ w ∂P, ∀ t, A.X t w = X t w)
    (hq : 0 < q) (hφ : 0 < φ) (hRoot : A.ψ φ = q)
    (hConv : ConvexOn ℝ (Ici 0) A.ψ) :
    let m := fun b : ℝ => ∫ p : Ω × E,
      Real.exp (b*pathInfAt X (e p.2) p.1) ∂P.prod ν
    (∀ b : ℝ, 0 < b → φ*(q-A.ψ b)*m b = q*(φ-b)) ∧
    (∀ b : ℝ, 0 < b → q = A.ψ b → 0 < deriv A.ψ b →
      m b = q / (φ*deriv A.ψ b)) := by sorry

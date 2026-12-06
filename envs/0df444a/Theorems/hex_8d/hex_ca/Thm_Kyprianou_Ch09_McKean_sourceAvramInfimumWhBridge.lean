-- Prove2me | Theorems.hex_8d.hex_ca.Thm_Kyprianou_Ch09_McKean_sourceAvramInfimumWhBridge
-- name    : Kyprianou.Ch09.McKean.sourceAvramInfimumWhBridge
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T05:23:26.451833+00:00
-- url     : https://prove2.me/theorems/8dcae31f-a3a5-512e-aca2-c8438c57ab26
-- title:
--   Avram infimum transform for the original source
-- statement:
--   Transport the actual independent-clock running infimum law, not merely scalar or model parameters, and apply the positive-discount cross identity.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal
set_option autoImplicit false

/-- Put the actual Chapter 9 measured clock and the original-clock Avram
Wiener–Hopf calculation on the same running-infimum observation. The
matched a.e. paths come from the existing Chapter 8 Avram realization. -/

theorem Kyprianou.Ch09.McKean.sourceAvramInfimumWhBridge {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (F F' : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q φ : ℝ)
    (hX : SourceModel P X F) (he : AEMeasurable e ν) (hDomain : McKeanDomain P ν X q e)
    (A : AvramDividend.Classical.SpectrallyNegativeLevy P F')
    (hA : ∀ᵐ w ∂P, ∀ t, A.X t w = X t w)
    (hq : 0 < q) (hφ : 0 < φ) (hRoot : A.ψ φ = q) :
    ∀ b : ℝ, 0 ≤ b → b < φ → A.ψ b < q →
      φ*(q-A.ψ b)*(∫ p : Ω × E, Real.exp (b*pathInfAt X (e p.2) p.1) ∂P.prod ν) =
        q*(φ-b) := by sorry

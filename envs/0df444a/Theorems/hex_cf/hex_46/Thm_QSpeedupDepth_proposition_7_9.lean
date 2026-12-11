-- Prove2me | Theorems.hex_cf.hex_46.Thm_QSpeedupDepth_proposition_7_9
-- name    : QSpeedupDepth.proposition_7_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:19.480593+00:00
-- url     : https://prove2.me/theorems/cf46f0e9-8978-52d0-bd75-e1c0c2b0ffb7
-- title:
--   Proposition 7.9 (p. 28): independent events, Pr[∪E_i] ≥ (1 − 1/e)·min{1, ΣPr[E_i]}
-- statement:
--   For a probability space and mutually independent events $E_1,\dots,E_m$: $\Pr[E_1\cup\dots\cup E_m]\ge(1-e^{-1})\min\{1,\sum_i\Pr[E_i]\}$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2608.19158v1, Proposition 7.9, p. 28

import Mathlib

set_option autoImplicit false

open MeasureTheory

namespace QSpeedupDepth

/-- **Proposition 7.9** (arXiv:2608.19158v1, p. 28). For independent events `E_1, …, E_m`,
`Pr[E_1 or ⋯ or E_m] ≥ (1 − e^{−1}) · min{1, Σ_i Pr[E_i]}`. -/
theorem proposition_7_9 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ) (E : Fin m → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (hind : ProbabilityTheory.iIndepSet E μ) :
    (1 - Real.exp (-1)) * min 1 (∑ i, μ.real (E i)) ≤ μ.real (⋃ i, E i) := by sorry

end QSpeedupDepth

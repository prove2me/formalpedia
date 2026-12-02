-- Prove2me | Theorems.hex_b4.hex_90.Thm_AvramDividend_Penalty2015_theorem5_3
-- name    : AvramDividend.Penalty2015.theorem5_3
-- status  : Open
-- author  : @WillR
-- created : 2026-12-01T19:10:24.41884+00:00
-- url     : https://prove2.me/theorems/b4907c6c-d3e5-57e2-8452-212dbb19178a
-- title:
--   Theorem 5.3 (Canonical Gerber–Shiu construction)
-- statement:
--   Translating an admissible payoff to zero preserves the payoff class. The canonical convolution is a Gerber–Shiu function, agrees with the payoff at the boundary, and has right derivatives on the nonnegative half-line. At an unbounded-variation boundary its right derivative agrees with the payoff's left derivative. Continuous payoff data yield a continuous transform, and continuously differentiable payoff data yield a continuously differentiable transform under unbounded variation.
-- source:
--   Avram, Palmowski and Pistorius (2015), DOI 10.1214/14-AAP1038, Theorem 5.3.

import Definitions.hex_45.hex_9b.Def_AvramDividend_Penalty2015_GerberShiu

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology Interval

set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

theorem theorem5_3 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (a : ℝ) (w : ℝ → ℝ) (hw : IsPayoff L.ν a w) :
    let F := gerberFunction L q W (shiftPayoff a w)
    IsPayoff L.ν 0 (shiftPayoff a w) ∧ IsGerberShiu L q a w F ∧ F 0 = w a ∧
    (¬ L.BoundedVariation → HasDerivWithinAt F (derivWithin w (Iic a) a) (Ici 0) 0) ∧
    (∀ x : ℝ, 0 ≤ x → ∃ d, HasDerivWithinAt F d (Ici x) x) ∧
    (ContinuousOn w (Iic a) → Continuous F) ∧
    (ContDiffOn ℝ 1 w (Iic a) → ¬ L.BoundedVariation → ContDiff ℝ 1 F) := by
  sorry

end AvramDividend.Penalty2015

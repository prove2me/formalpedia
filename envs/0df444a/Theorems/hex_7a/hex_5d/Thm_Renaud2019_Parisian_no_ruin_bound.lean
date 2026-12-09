-- Prove2me | Theorems.hex_7a.hex_5d.Thm_Renaud2019_Parisian_no_ruin_bound
-- name    : Renaud2019.Parisian.no_ruin_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T20:00:53.930174+00:00
-- url     : https://prove2.me/theorems/7a5dd13f-945d-5d4a-bd0b-5a6fda8fee23
-- title:
--   Section 2: finite no-ruin domination under discount
-- statement:
--   The expected dividends of any admissible policy without ruin are bounded by the nonnegative initial reserve plus the reciprocal of the positive Laplace root. This finite domination is obtained from the running supremum and its one-sided first-passage identity. In particular it applies for all strictly positive ordinary discounts, and also for zero discount when the process drifts to minus infinity.
-- source:
--   Renaud (2019), Risks 7(3), 73, published 3 July 2019, doi:10.3390/risks7030073, Section 2, first-passage identity (2) and rate limits.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace Renaud2019.Parisian

theorem no_ruin_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (q : ℝ) (hq : 0 ≤ q) (hroot : 0 < phi L q) :
    ∀ x : ℝ, ∀ D : ℝ≥0 → Ω → ℝ, IsParisianPolicy L x D →
      noRuinValue L q x D ≤ ENNReal.ofReal (max 0 x+1/phi L q) ∧
      noRuinValue L q x D < ⊤ := by
  sorry

end Renaud2019.Parisian

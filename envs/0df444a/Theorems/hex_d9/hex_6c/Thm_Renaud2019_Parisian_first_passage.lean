-- Prove2me | Theorems.hex_d9.hex_6c.Thm_Renaud2019_Parisian_first_passage
-- name    : Renaud2019.Parisian.first_passage
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T20:00:05.721128+00:00
-- url     : https://prove2.me/theorems/d96c3653-26fd-5295-acb3-9dca1c8a06b1
-- title:
--   Section 2 (2): upward first-passage Laplace transform
-- statement:
--   The largest nonnegative root exists, and the discounted finite strict upward-passage probability from an initial reserve no greater than the boundary is the exponential of minus that root times the distance to the boundary. Discount zero retains the probability of finite passage.
-- source:
--   Renaud (2019), Risks 7(3), 73, published 3 July 2019, doi:10.3390/risks7030073, Equation (2).

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace Renaud2019.Parisian

theorem first_passage {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (r : ℝ) (hr : 0 ≤ r) :
    IsGreatest {a : ℝ | 0 ≤ a ∧ L.ψ a = r} (phi L r) ∧
    ∀ x b : ℝ, x ≤ b →
      (∫⁻ ω, finiteDiscount r (firstUp L x b ω) ∂P) =
        ENNReal.ofReal (Real.exp (-phi L r*(b-x))) := by
  sorry

end Renaud2019.Parisian

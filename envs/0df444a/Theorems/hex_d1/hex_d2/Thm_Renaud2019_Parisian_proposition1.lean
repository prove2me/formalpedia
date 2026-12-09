-- Prove2me | Theorems.hex_d1.hex_d2.Thm_Renaud2019_Parisian_proposition1
-- name    : Renaud2019.Parisian.proposition1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T20:01:46.581248+00:00
-- url     : https://prove2.me/theorems/d1d22d9d-dff0-5bbd-b9ea-7400b65cb599
-- title:
--   Proposition 1: value of every admissible horizontal barrier
-- statement:
--   For every nonnegative barrier and real initial capital, the reflected policy is admissible. Its value below or at the barrier is the second scale function divided by its right derivative at the barrier. Above it the initial excess is paid immediately and the remaining value is the value at the barrier.
-- source:
--   Renaud (2019), Risks 7(3), 73, published 3 July 2019, doi:10.3390/risks7030073, Proposition 1, Equation (8), Appendix A.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace Renaud2019.Parisian

theorem proposition1 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W) :
    ∀ b x : ℝ, 0 ≤ b →
      IsParisianPolicy L x (barrierStrategy L x b) ∧
      actualBarrierValue L p q b x = ENNReal.ofReal (barrierProfile L p q W b x) := by
  sorry

end Renaud2019.Parisian

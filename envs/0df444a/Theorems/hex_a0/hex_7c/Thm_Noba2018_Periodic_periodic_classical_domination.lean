-- Prove2me | Theorems.hex_a0.hex_7c.Thm_Noba2018_Periodic_periodic_classical_domination
-- name    : Noba2018.Periodic.periodic_classical_domination
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:50:33.807785+00:00
-- url     : https://prove2.me/theorems/a07c7de6-ce9f-52c3-9869-a05a72058278
-- title:
--   Support: periodic payoffs bounded by the classical supremum
-- statement:
--   The supremum of the periodic dividend values is at most the classical dividend supremum for the same risk process and discount.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; Section 6, classical upper bound in Proposition 6.1.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem periodic_classical_domination {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (q : ℝ) (hq : 0 < q) :
    ∀ x ≥ 0, optimalValue L q x T ≤ valueFunction L q x := by
  sorry

end Noba2018.Periodic

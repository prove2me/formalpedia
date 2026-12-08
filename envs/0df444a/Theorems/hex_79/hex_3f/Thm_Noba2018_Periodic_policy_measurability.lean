-- Prove2me | Theorems.hex_79.hex_3f.Thm_Noba2018_Periodic_policy_measurability
-- name    : Noba2018.Periodic.policy_measurability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:48:56.145899+00:00
-- url     : https://prove2.me/theorems/793feeb7-179c-58d3-87f8-3fcff1e9e3ab
-- title:
--   Support: controlled paths and measurable ruin
-- statement:
--   Every admissible policy has an adapted jointly measurable cumulative payment process, a jointly measurable right-continuous reserve, measurable ruin, and nondecreasing payments almost surely. Almost surely the available reserve at each observation equals the left limit of the controlled reserve.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; Sections 2.2–3, supporting construction.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem policy_measurability {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (x : ℝ) (a : ℕ → Ω → ℝ) (ha : IsPolicy L x T a) :
    Adapted 𝓕 (paid T a) ∧
    Measurable (Function.uncurry (paid T a)) ∧
    Measurable (Function.uncurry (reserve L x T a)) ∧
    Measurable (ruin L x T a) ∧
    (∀ᵐ ω ∂P, Monotone (fun t => paid T a t ω)) ∧
    (∀ ω t, ContinuousWithinAt (fun s => reserve L x T a s ω) (Ici t) t) ∧
    (∀ᵐ ω ∂P, ∀ n, Tendsto (fun s => reserve L x T a s ω)
      (𝓝[<] (T n ω)) (𝓝 (available L x T a n ω))) := by
  sorry

end Noba2018.Periodic

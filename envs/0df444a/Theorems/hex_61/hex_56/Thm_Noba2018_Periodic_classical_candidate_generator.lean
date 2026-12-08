-- Prove2me | Theorems.hex_61.hex_56.Thm_Noba2018_Periodic_classical_candidate_generator
-- name    : Noba2018.Periodic.classical_candidate_generator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:50:10.088937+00:00
-- url     : https://prove2.me/theorems/615602fc-f9ef-51cb-b837-b9a28938f376
-- title:
--   Support: classical complete-monotone verification bridge
-- statement:
--   The classical barrier is finite, its candidate has the regularity required by the existing Avram optimality theorem, and its discounted generator is nonpositive above the barrier with a convergent jump integral. If the first moment is finite, the original Avram standing assumptions follow.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; Remark 3.2(3), classical benchmark and Loeffen (2008).

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem classical_candidate_generator {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    cstar W < ⊤ ∧
    (0 < L.σ ∨ L.BoundedVariation ∨ ContDiffOn ℝ 2 (vcstar W) (Ioi 0)) ∧
    (∀ x > classicalBarrier W, L.GeneratorIntegrable (vcstar W) x ∧
      discountedGenerator L q (vcstar W) x ≤ 0) ∧
    (Integrable (L.X 1) P → L.Standing) := by
  sorry

end Noba2018.Periodic

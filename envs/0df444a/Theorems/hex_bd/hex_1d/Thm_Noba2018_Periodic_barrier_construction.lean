-- Prove2me | Theorems.hex_bd.hex_1d.Thm_Noba2018_Periodic_barrier_construction
-- name    : Noba2018.Periodic.barrier_construction
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:41:44.793375+00:00
-- url     : https://prove2.me/theorems/bd1d40e0-ef44-5f18-a109-9dff5beccaa8
-- title:
--   Section 3 (3.1)–(3.4): actual periodic reflection
-- statement:
--   The record recursion implements the periodic barrier: at every observation it pays the positive excess over the barrier and leaves the minimum of the available reserve and barrier. It is admissible for all nonnegative starting reserves and barriers.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; arXiv:1708.01678, Equations (3.1)–(3.4).

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem barrier_construction {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T) :
    ∀ x b : ℝ, 0 ≤ x → 0 ≤ b →
      IsPolicy L x T (barrierPayments L x b T) ∧
      (∀ ω n, barrierPayments L x b T n ω =
        max 0 (available L x T (barrierPayments L x b T) n ω-b)) ∧
      (∀ ω n, reserve L x T (barrierPayments L x b T) (T n ω) ω =
        min b (available L x T (barrierPayments L x b T) n ω)) := by
  sorry

end Noba2018.Periodic

-- Prove2me | Theorems.hex_a4.hex_4e.Thm_AvramDividend_Classical_avram_locmoll_cadlag_no_upward_fine_cells
-- name    : AvramDividend.Classical.avram_locmoll_cadlag_no_upward_fine_cells
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T10:14:09.456828+00:00
-- url     : https://prove2.me/theorems/a44e8c5e-faec-4a5b-8a9d-65b1e2189cb4
-- title:
--   A compact cadlag path without upward jumps has vanishing maximal upward increments on fine ordered cells
-- statement:
--   A compact cadlag path without upward jumps has vanishing maximal upward increments on fine ordered cells
-- source:
--   Capped source expectation convergence 3b998e23-2ac6-4464-8fbc-b10c776ba4d7

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_cadlag_no_upward_fine_cells
    (Y : ℝ≥0 → ℝ) (T : ℝ≥0)
    (a b : ℕ → ℕ → ℝ≥0)
    (hab : ∀ n i, a n i ≤ b n i)
    (hbound : ∀ n i, b n i ≤ T)
    (hwidth : ∀ (is ns : ℕ → ℕ), Tendsto ns atTop (atTop : Filter ℕ) →
      Tendsto (fun k => (b (ns k) (is k) : ℝ) - (a (ns k) (is k) : ℝ)) atTop (𝓝 (0 : ℝ)))
    (hL : ∀ t, t ≤ T → Tendsto Y (𝓝[<] t) (𝓝 (Function.leftLim Y t)))
    (hR : ∀ t, t ≤ T → ContinuousWithinAt Y (Ici t) t)
    (hjump : ∀ t, 0 < t → t ≤ T → Y t - Function.leftLim Y t ≤ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, Y (b n i) - Y (a n i) < ε := by sorry

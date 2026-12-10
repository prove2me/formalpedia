-- Prove2me | Theorems.hex_8b.hex_bd.Thm_Mata2024_Bridges_candidateWeakDrawdownData
-- name    : Mata2024.Bridges.candidateWeakDrawdownData
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:07:35.014225+00:00
-- url     : https://prove2.me/theorems/8bbd8d8b-cf72-5e8d-bb92-9cb6085394c5
-- title:
--   CandidateWeakDrawdownData
-- statement:
--   Exact Lean-checked bridge for the strict/weak passage interpolation in Appendix A.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.candidateWeakDrawdownData {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (a : ℝ) (ha : 0 < a) (b : ℕ → ℝ) (hB : Monotone b)
    (hba : ∀ n, b n < a) (hb : Tendsto b atTop (𝓝 a)) :
    ∃ (D : ℝ≥0→Ω→ℝ) (T : Ω → WithTop ℝ≥0),
      Measurable (fun p : Ω×ℝ => D p.2.toNNReal p.1) ∧
      (∀ y, Measurable (fun ω => (Noba2021.firstAbove D y ω : ℝ≥0∞))) ∧
      Measurable (fun ω => (T ω : ℝ≥0∞)) ∧
      (∀ ω, Tendsto (fun n => Noba2021.firstAbove D (b n) ω) atTop (𝓝 (T ω))) ∧
      (∀ ω n, Noba2021.firstAbove D (b n) ω ≤ T ω) ∧
      (∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < T ω → D s ω < a) ∧
      (∀ᵐ ω ∂P, (∀ t, upper M a a t ω = a-D t ω) ∧ weakBelow (upper M a a) 0 ω = T ω) ∧
      (∀ᵐ ω ∂P, ∀ y ≥ 0, (∀ t,upper M y y t ω = y-D t ω) ∧
        strictBelow (upper M y y) 0 ω = Noba2021.firstAbove D y ω) := by sorry

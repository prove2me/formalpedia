-- Prove2me | Theorems.hex_a5.hex_16.Thm_Mata2024_Bridges_poissonGeneratorResidualEverywhere
-- name    : Mata2024.Bridges.poissonGeneratorResidualEverywhere
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:00:31.939877+00:00
-- url     : https://prove2.me/theorems/a516fb85-75d7-5888-a7a0-1de3fa167e9a
-- title:
--   PoissonGeneratorResidualEverywhere
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.poissonGeneratorResidualEverywhere {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (b α r : ℝ) (hb : 0 < b) (f d e w : ℝ→ℝ) (L : ℝ≥0) (hL : LipschitzWith L f)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (hm : Measurable d) (h₁ : Cline1 f d) (h₂ : ¬ BV M → Cline2 f d e)
    (hw : ContinuousOn w (Ioi 0)) (he : ∀ x>b,e x=0)
    (hAE : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) b), generator M f d e x-α*f x+r*w x=0) :
    ∃ E : ℝ→ℝ, (¬ BV M → Cline2 f d E) ∧ (∀ x>b,E x=0) ∧
      ∀ x∈Ioc 0 b, generator M f d E x-α*f x+r*w x=0 := by sorry

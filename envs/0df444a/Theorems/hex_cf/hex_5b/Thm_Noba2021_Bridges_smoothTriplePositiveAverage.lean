-- Prove2me | Theorems.hex_cf.hex_5b.Thm_Noba2021_Bridges_smoothTriplePositiveAverage
-- name    : Noba2021.Bridges.smoothTriplePositiveAverage
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:57:38.091017+00:00
-- url     : https://prove2.me/theorems/cf5b26d9-bb67-5057-b422-a40a8ec23e19
-- title:
--   Smooth slope-constrained approximations preserving the generator inequality
-- statement:
--   Three one-sided interval averages preserve the actual generator sign and the original control slopes, with global second- and third-derivative bounds.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_3f.hex_7c.Thm_Noba2021_Bridges_positiveAverageRetainsClass
import Theorems.hex_7f.hex_52.Thm_Noba2021_Bridges_positiveAveragePreservesGenerator
import Theorems.hex_f1.hex_d1.Thm_Noba2021_Bridges_positiveAverageIncreasesSmoothness
import Theorems.hex_5d.hex_28.Thm_Noba2021_Bridges_positiveAverageDerivativeCommutes
import Theorems.hex_d0.hex_c1.Thm_Noba2021_Bridges_positiveAverageDerivativeControl
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.smoothTriplePositiveAverage {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w d e : ℝ → ℝ) (hw₁ : Cline1 w d) (hw₂ : ¬ BV M → Cline2 w d e)
    (β q ε : ℝ) (hβ : 0 < β) (hε : 0 < ε) (hw : Slopes w β)
    (hG : ∀ x > 0, generator M w d e x-q*w x ≤ 0) :
    ∃ G : ℝ → ℝ, Slopes G β ∧ LipschitzWith (⟨β,hβ.le⟩:ℝ≥0) G ∧ ContDiff ℝ 3 G ∧
      (∀ x, |G x-w x| ≤ 6*β*ε) ∧
      (∃ B₂ B₃ : ℝ, 0 ≤ B₂ ∧ 0 ≤ B₃ ∧
        (∀ x, |iteratedDeriv 2 G x|≤B₂) ∧ (∀ x, |iteratedDeriv 3 G x|≤B₃)) ∧
      ∀ x ≥ 0, generator M G (deriv G) (iteratedDeriv 2 G) x-q*G x ≤ 0 := by sorry

-- Prove2me | Theorems.hex_58.hex_40.Thm_Noba2021_Bridges_controlledGridStepExact
-- name    : Noba2021.Bridges.controlledGridStepExact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:55.610987+00:00
-- url     : https://prove2.me/theorems/58408e24-9ccd-50f2-bfd2-1587a1395c35
-- title:
--   Exact controlled reserve-grid identity before taking the cash error limit
-- statement:
--   Separate the actual controlled reserve increment into the conditional free Lévy step and the exact cell payoff correction, retaining dividend and injection cash separately.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_88.hex_90.Thm_Noba2021_Bridges_levyLevelIntegrable
import Theorems.hex_fe.hex_11.Thm_Noba2021_Bridges_levyIncrementIndependentOfPast
import Theorems.hex_24.hex_fe.Thm_Noba2021_Bridges_levyIncrementLawGridMean
import Theorems.hex_7e.hex_bf.Thm_Noba2021_Bridges_admissibleFiniteCashIntegrable
import Theorems.hex_f1.hex_8e.Thm_Noba2021_Bridges_independentAdditiveTransition
import Theorems.hex_34.hex_47.Thm_Noba2021_Bridges_lipschitzAdditiveTransition
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.controlledGridStepExact {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q x β : ℝ) (hq : 0 ≤ q) (π : Policy Ω) (hπ : Admissible M q x π)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (s d : ℝ≥0) :
    let U := reserve M x π
    let l (ω : Ω) := π.L (s+d) ω-π.L s ω
    let r (ω : Ω) := π.R (s+d) ω-π.R s ω
    let E (ω : Ω) := w (U (s+d) ω)-w (U (s+d) ω+l ω-r ω)+l ω-β*r ω
    Integrable E P ∧
      (∫ ω, w (U (s+d) ω) ∂P)+(∫ ω, l ω ∂P)-β*(∫ ω, r ω ∂P) =
        (∫ ω, ∫ z, w (U s ω+M.X d z) ∂P ∂P)+(∫ ω, E ω ∂P) := by sorry

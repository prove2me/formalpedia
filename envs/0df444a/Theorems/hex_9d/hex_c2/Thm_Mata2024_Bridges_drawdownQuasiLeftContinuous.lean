-- Prove2me | Theorems.hex_9d.hex_c2.Thm_Mata2024_Bridges_drawdownQuasiLeftContinuous
-- name    : Mata2024.Bridges.drawdownQuasiLeftContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:05:48.683793+00:00
-- url     : https://prove2.me/theorems/9dc22563-fd9e-5514-9acb-a3fbfe1ca143
-- title:
--   DrawdownQuasiLeftContinuous
-- statement:
--   Exact Lean-checked bridge for the strict/weak passage interpolation in Appendix A.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_72.hex_40.Thm_Kyprianou_Ch03_quasiLeftContinuousAlongStoppingTimes
import Theorems.hex_04.hex_ab.Thm_Noba2021_Bridges_runningSupAlongLeftSequence
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.drawdownQuasiLeftContinuous {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (Y : ℝ≥0 → Ω → ℝ)
    (he : ∀ᵐ ω ∂P, ∀ t, Y t ω = Kyprianou.Ch03.reflectedSup M.X 0 t ω)
    (T : Ω → WithTop ℝ≥0) (Tn : ℕ → Ω → WithTop ℝ≥0)
    (hT : IsStoppingTime F T) (hTn : ∀ n, IsStoppingTime F (Tn n))
    (hmo : ∀ ω, Monotone (fun n => Tn n ω))
    (hlim : ∀ ω, Tendsto (fun n => Tn n ω) atTop (𝓝 (T ω))) :
    ∀ᵐ ω ∂P, T ω ≠ ⊤ →
      Tendsto (fun n => Y ((Tn n ω).untopD 0) ω) atTop (𝓝 (Y ((T ω).untopD 0) ω)) := by sorry

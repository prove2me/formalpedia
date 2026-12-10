-- Prove2me | Theorems.hex_85.hex_3a.Thm_Mata2024_Bridges_hresAsDrawdownOccupation
-- name    : Mata2024.Bridges.hresAsDrawdownOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:37:48.114447+00:00
-- url     : https://prove2.me/theorems/853a856f-de72-56f9-8c35-a8125e321852
-- title:
--   hresAsDrawdownOccupation
-- statement:
--   The stated killed upper resolvent equals the actual drawdown occupation including time zero.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.hresAsDrawdownOccupation {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (α a : ℝ) (ha : 0 ≤ a) (f : ℝ→ℝ) :
    let D (t : ℝ≥0) (ω : Ω) := LevyExtrema.SBA.runSup (fun u => M.X u ω) t-M.X t ω
    Hres M α a f a =
      ∫ ω, ∫ t in Ici (0:ℝ),
        if (t.toNNReal:WithTop ℝ≥0)<Noba2021.firstAbove D a ω
        then Real.exp (-α*t)*f (a-D t.toNNReal ω) else 0 ∂volume ∂P := by sorry

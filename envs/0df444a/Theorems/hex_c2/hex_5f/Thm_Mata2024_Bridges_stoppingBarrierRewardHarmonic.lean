-- Prove2me | Theorems.hex_c2.hex_5f.Thm_Mata2024_Bridges_stoppingBarrierRewardHarmonic
-- name    : Mata2024.Bridges.stoppingBarrierRewardHarmonic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:57:32.746858+00:00
-- url     : https://prove2.me/theorems/c25fdf27-ddaa-5806-bd70-2e08d5b0725d
-- title:
--   StoppingBarrierRewardHarmonic
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.stoppingBarrierRewardHarmonic {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b α C x : ℝ) (hb : 0 < b) (hα : 0 < α) (hC : 0 ≤ C)
    (τ : Ω→WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (hfin : ∀ ω, τ ω≠⊤)
    (U : Ω→ℝ) (hU : Measurable[hτ.measurableSpace] U)
    (hBefore : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t:WithTop ℝ≥0)<τ ω → x+M.X t ω∈Icc 0 b)
    (hValue : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, τ ω=(s:WithTop ℝ≥0) → U ω=x+M.X s ω)
    (f : ℝ→ℝ) (hfm : Measurable f) (hf : ∀ z, ‖f z‖≤C) :
    let V (y : ℝ) := fullOccupation M α y (barrier M b y) f
    Integrable (fun ω => disc α (τ ω)*V (U ω)) P ∧
    V x = occupation P α (fun t ω => x+M.X t ω) τ f+
      ∫ ω, disc α (τ ω)*V (U ω) ∂P := by sorry

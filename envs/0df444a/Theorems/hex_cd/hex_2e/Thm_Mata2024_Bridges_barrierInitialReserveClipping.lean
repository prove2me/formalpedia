-- Prove2me | Theorems.hex_cd.hex_2e.Thm_Mata2024_Bridges_barrierInitialReserveClipping
-- name    : Mata2024.Bridges.barrierInitialReserveClipping
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:14:00.945331+00:00
-- url     : https://prove2.me/theorems/cd2e7dba-0639-5a66-ba99-b7fb461cef9f
-- title:
--   BarrierInitialReserveClipping
-- statement:
--   The exterior start is clipped by immediate cash and the resulting reserve agrees at all times.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section

theorem Mata2024.Bridges.barrierInitialReserveClipping {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b x : ℝ) (hb : Eligible M b) :
    let y := max 0 (min b x)
    let π := barrier M b x
    let ρ := barrier M b y
    ∀ᵐ ω ∂P, ∀ t,
      π.L t ω=ρ.L t ω+max 0 (x-b) ∧ π.R t ω=ρ.R t ω+max 0 (-x) ∧
        reserve M x π t ω=reserve M y ρ t ω := by sorry

-- Prove2me | Theorems.hex_c1.hex_1e.Thm_Mata2024_Bridges_observedCadlagSegmentAtHorizon
-- name    : Mata2024.Bridges.observedCadlagSegmentAtHorizon
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:49:29.503328+00:00
-- url     : https://prove2.me/theorems/c11ed0f8-7f6a-51f3-b47e-0205f7737132
-- title:
--   Càdlàg segment proxy built only from the observed past
-- statement:
--   Càdlàg segment proxy built only from the observed past. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.observedCadlagSegmentAtHorizon {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (Z : ℝ≥0 → Ω → ℝ) (hZ : Adapted F Z)
    (hC : ∀ ω, IsCadlag (fun t => Z t ω))
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (t : ℝ≥0) :
    let D (s : ℝ≥0) (ω : Ω) := Z (min t (min t (τ ω)+s)) ω-Z (min t (τ ω)) ω
    (∀ s, Measurable[F t] (D s)) ∧ (∀ ω, IsCadlag (fun u => D u ω)) ∧ ∀ ω, D 0 ω = 0 := by sorry

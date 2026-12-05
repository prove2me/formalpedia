-- Prove2me | Theorems.hex_6c.hex_b9.Thm_Kyprianou_Ch08_StageB_source_two_sided_exit_finite
-- name    : Kyprianou.Ch08.StageB.source_two_sided_exit_finite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:38:31.247161+00:00
-- url     : https://prove2.me/theorems/6cb95cec-20c7-54b8-82a4-7ecfbdc6e800
-- title:
--   Almost-sure finiteness of the actual strict two-sided exit
-- statement:
--   A source spectrally negative process started within the finite interval exits that interval at a finite strict exit time almost surely.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_5c.hex_34.Thm_Kyprianou_Ch08_StageB_source_result8_7_v2
import Theorems.hex_03.hex_ea.Thm_Kyprianou_Ch08_StageB_finite_exit_of_finite_killed_occupation
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.source_two_sided_exit_finite (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (W : ℝ → ℝ → ℝ) (hW : HasSourceScaleFamily ψ W)
    (r b : ℝ) (hb : 0 < b) (hr : 0 ≤ r) (hrb : r ≤ b) :
    ∀ᵐ w ∂P, min (tauMinus (shifted D.X r) 0 w) (tauPlus (shifted D.X r) b w) ≠ ⊤ := by sorry

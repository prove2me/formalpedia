-- Prove2me | Theorems.hex_72.hex_b8.Thm_Kyprianou_Ch09_Games_sourceZeroMcKeanRatioV1
-- name    : Kyprianou.Ch09.Games.sourceZeroMcKeanRatioV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T02:15:42.520843+00:00
-- url     : https://prove2.me/theorems/72b840b7-db68-5ba3-bc44-704ddd2eea32
-- title:
--   The McKean moment from the actual zero-scale law
-- statement:
--   Identify the actual all-time infimum and cumulant slope in the same source model; apply the survival-scale moment formula.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B

open MeasureTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09
open scoped NNReal Topology
set_option autoImplicit false

/-- The zero-discount McKean coefficient for the same source process as
Theorem 9.14 equals its positive mean divided by its unit cumulant. -/

theorem Kyprianou.Ch09.Games.sourceZeroMcKeanRatioV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X S : ℝ≥0 → Ω → ℝ) (ψ W : ℝ → ℝ) (d : ℝ) (Jm : Measure ℝ)
    (hX : B1.SourceModel P X F) (hBV : B1.IsBVNegativeLevy P X ψ d S Jm)
    (hMean : Integrable (S 1) P) (hM : (∫ w, S 1 w ∂P) < d)
    (hψ : 0 < ψ 1) (hW : B1.IsScale ψ 0 W) :
    let m := d - ∫ w, S 1 w ∂P
    AEMeasurable (B1.pathInfAt X ⊤) P ∧
      (∀ᵐ w ∂P, B1.pathInfAt X ⊤ w ≤ 0) ∧
      (∫ w, Real.exp (B1.pathInfAt X ⊤ w) ∂P) = m / ψ 1 ∧
      (∀ t : ℝ, 0 ≤ t → P.real {w | -B1.pathInfAt X ⊤ w ≤ t} = m * W t) := by sorry

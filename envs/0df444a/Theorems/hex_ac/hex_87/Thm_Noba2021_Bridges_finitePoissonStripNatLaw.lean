-- Prove2me | Theorems.hex_ac.hex_87.Thm_Noba2021_Bridges_finitePoissonStripNatLaw
-- name    : Noba2021.Bridges.finitePoissonStripNatLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:33:54.379307+00:00
-- url     : https://prove2.me/theorems/ac87e8d0-ac87-5206-b94e-5176f0cd4349
-- title:
--   Natural-count law of each finite Poisson rectangle
-- statement:
--   Read the abstract extended-real count as a natural number and derive the exact Poisson law by measurable pushforward.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_89.hex_67.Thm_Noba2021_Bridges_nNRealPoissonRectangleIntensity
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finitePoissonStripNatLaw {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (N : Ω → Measure (ℝ≥0 × ℝ))
    (hN : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P
      ((Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ)))).prod ν) N)
    (s t : ℝ≥0) (B : Set ℝ) (hB : MeasurableSet B) :
    let R := Ioc s t ×ˢ B
    Measurable (fun ω => ⌊(N ω R).toReal⌋₊) ∧
      P.map (fun ω => ⌊(N ω R).toReal⌋₊)=poissonMeasure ((t-s)*(ν B).toNNReal) := by sorry

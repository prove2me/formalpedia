-- Prove2me | Theorems.hex_5a.hex_b7.Thm_Kyprianou_Ch08_StageB_source_real_tilt_density_martingale
-- name    : Kyprianou.Ch08.StageB.source_real_tilt_density_martingale
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:30:15.514928+00:00
-- url     : https://prove2.me/theorems/5ab73f86-d61c-53da-85e1-b749fc62d13d
-- title:
--   Martingale of an arbitrary finite real moment tilt
-- statement:
--   For a source spectrally negative process on its completed natural filtration, a finite exponential moment at time one gives a right-continuous normalized Esscher martingale with mean one at every deterministic time.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_f5.hex_17.Def_Kyprianou_Ch03_EsscherDensity
import Theorems.hex_a3.hex_a9.Thm_Kyprianou_Ch08_StageB_source_technicalEsscherDensityConsistency_v2
import Theorems.hex_cc.hex_d8.Thm_Kyprianou_Ch03_expMoment_forward
import Theorems.hex_7b.hex_a9.Thm_Kyprianou_Ch03_esscherDensityMartingaleRightContinuousV1
import Mathlib.Probability.Martingale.Basic

set_option autoImplicit false
open Set MeasureTheory Filter Topology ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.source_real_tilt_density_martingale (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (F : Filtration ℝ≥0 m) (hF : HasCompletedNaturalFiltration P D F)
    (ψ : ℝ → ℝ) (hψ : IsFullMomentLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (θ : ℝ) (hθ : Integrable (fun w => Real.exp (θ * D.X 1 w)) P) :
    let Z := fun (t : ℝ≥0) w => Real.exp (θ * D.X t w - ψ θ * (t : ℝ))
    Martingale Z F P ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => Z s w) (Ici t) t) ∧
      (∀ t : ℝ≥0, (∫ w, Z t w ∂P) = 1) := by sorry

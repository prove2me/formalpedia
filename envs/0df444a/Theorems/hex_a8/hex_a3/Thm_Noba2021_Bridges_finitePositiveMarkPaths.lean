-- Prove2me | Theorems.hex_a8.hex_a3.Thm_Noba2021_Bridges_finitePositiveMarkPaths
-- name    : Noba2021.Bridges.finitePositiveMarkPaths
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:13:54.194399+00:00
-- url     : https://prove2.me/theorems/a8a35d3a-2abe-572a-baf6-96753eada10a
-- title:
--   Independent core and mark path facts
-- statement:
--   Read the actual core derivative-side behaviour at the independent diffuse arrival time.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.finitePositiveMarkPaths {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Measure Ξ) [IsProbabilityMeasure R]
    (ρ μ : Measure ℝ) [IsProbabilityMeasure ρ] [NullSingletonClass ρ] [IsProbabilityMeasure μ]
    (Y : Ω → ℝ≥0 → ℝ) (J : Ξ → ℝ≥0 → ℝ) (T L : Ξ → ℝ)
    (hYm : Measurable Y) (hY : IsLevyProcess (fun t ω => Y ω t) P)
    (hJ : IsLevyProcess (fun t ω => J ω t) R)
    (hTm : AEMeasurable T R) (hLm : AEMeasurable L R)
    (hLaw : R.map (fun ω => (T ω,L ω))=ρ.prod μ)
    (hM : ∀ᵐ w ∂ R, let s := (T w).toNNReal
      0 < T w ∧ L w=J w s ∧ 0 < L w ∧ (∀ t < s,J w t=0))
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)))
    (N : AvramDividend.Classical.SpectrallyNegativeLevy P.completion F)
    (hN : ∀ᵐ w ∂P.completion, ∀ t,N.X t w=Y w t) :
    ∀ᵐ w ∂P.prod R,
      let s := (T w.2).toNNReal
      IsCadlag (Y w.1) ∧ IsCadlag (fun t => Y w.1 t+J w.2 t) ∧
      Y w.1 0+J w.2 0=0 ∧ 0 < T w.2 ∧ L w.2=J w.2 s ∧ 0 < L w.2 ∧
      (∀ t < s,J w.2 t=0) ∧
      (∀ t l : ℝ, 0 < t →
        Tendsto (fun u : ℝ => if u < 0 then 0 else Y w.1 u.toNNReal) (𝓝[<] t) (𝓝 l) →
          Y w.1 t.toNNReal ≤ l) ∧
      Tendsto (fun u : ℝ => if u < 0 then 0 else Y w.1 u.toNNReal) (𝓝[<] (s:ℝ)) (𝓝 (Y w.1 s)) := by sorry

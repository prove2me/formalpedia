-- Prove2me | Theorems.hex_6b.hex_e3.Thm_Mata2024_Bridges_finitePositiveCorePackage
-- name    : Mata2024.Bridges.finitePositiveCorePackage
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:30:17.077406+00:00
-- url     : https://prove2.me/theorems/6be3d8b9-f622-54d5-b863-7d68c50abb4a
-- title:
--   FinitePositiveCorePackage
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_8d.hex_81.Thm_Noba2021_Bridges_finitePositiveActualLevyDecompositionWithChapterEight
import Theorems.hex_f7.hex_ce.Thm_Noba2021_Bridges_completedCoreWithUsualRiskWithChapterEight
import Theorems.hex_6e.hex_7e.Thm_Noba2021_Bridges_finitePositiveCoreIsUnboundedVariation
import Theorems.hex_a8.hex_a3.Thm_Noba2021_Bridges_finitePositiveMarkPaths
import Theorems.hex_d6.hex_3f.Thm_Noba2021_Bridges_exponentialArrivalIsDiffuse
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021 AvramDividend.Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.finitePositiveCorePackage {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (hV : ¬ Noba2021.BV M) (hfin : M.ν (Ioi 0)<⊤) (hpos : 0<M.ν (Ioi 0)) :
    let r := (M.ν (Ioi 0)).toReal
    ∃ (Λ Ξ : Type) (mΛ : MeasurableSpace Λ) (mΞ : MeasurableSpace Ξ),
      letI : MeasurableSpace Λ := mΛ
      letI : MeasurableSpace Ξ := mΞ
      ∃ (Q : Measure Λ) (R : Measure Ξ) (Y : ℝ≥0→Λ→ℝ) (J : ℝ≥0→Ξ→ℝ)
        (FQ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Λ Q)))
        (L : SpectrallyNegativeLevy Q.completion FQ) (T A : Ξ→ℝ) (μ : Measure ℝ),
        IsProbabilityMeasure Q ∧ IsProbabilityMeasure R ∧ IsProbabilityMeasure μ ∧
        (∀ t, Measurable (Y t)) ∧ (∀ t, Measurable (J t)) ∧
        (∀ᵐ ω ∂Q.completion, ∀ t,L.X t ω=Y t ω) ∧ ¬L.BoundedVariation ∧ Noba2018.Periodic.RiskModel L ∧
        P.map (fun ω t => M.X t ω)=(Q.prod R).map (fun p : Λ×Ξ => fun t => Y t p.1+J t p.2) ∧
        AEMeasurable T R ∧ AEMeasurable A R ∧
        R.map (fun w => (T w,A w))=(expMeasure r).prod μ ∧
        (∀ᵐ w ∂Q,IsCadlag (fun t => Y t w) ∧ Y 0 w=0) ∧
        ∀ᵐ p ∂Q.prod R, let s := (T p.2).toNNReal
          IsCadlag (fun t => Y t p.1) ∧ IsCadlag (fun t => Y t p.1+J t p.2) ∧
          Y 0 p.1+J 0 p.2=0 ∧ Y 0 p.1=0 ∧ 0<T p.2 ∧ A p.2=J s p.2 ∧ 0<A p.2 ∧
          (∀ t<s,J t p.2=0) ∧
          (∀ t l : ℝ, 0<t →
            Tendsto (fun u : ℝ => if u<0 then 0 else Y u.toNNReal p.1) (𝓝[<] t) (𝓝 l) →
              Y t.toNNReal p.1≤l) ∧
          Tendsto (fun u : ℝ => if u<0 then 0 else Y u.toNNReal p.1) (𝓝[<] (s:ℝ)) (𝓝 (Y s p.1)) := by sorry

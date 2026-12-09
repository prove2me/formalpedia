-- Prove2me | Theorems.hex_8d.hex_81.Thm_Noba2021_Bridges_finitePositiveActualLevyDecompositionWithChapterEight
-- name    : Noba2021.Bridges.finitePositiveActualLevyDecompositionWithChapterEight
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:47:20.261234+00:00
-- url     : https://prove2.me/theorems/8d815643-943d-561e-835e-62fb45b8a0b5
-- title:
--   Chapter 8 compatible FinitePositiveActualLevyDecomposition
-- statement:
--   Use exactly the standard Chapter 8 exponent definition for the same Lévy process construction.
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
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finitePositiveActualLevyDecompositionWithChapterEight {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hfin : M.ν (Ioi 0)<⊤) (hpos : 0<M.ν (Ioi 0)) :
    let lam := M.ν.restrict (Ioi 0)
    ∃ (Λ Ξ : Type) (mΛ : MeasurableSpace Λ) (mΞ : MeasurableSpace Ξ),
      letI : MeasurableSpace Λ := mΛ
      letI : MeasurableSpace Ξ := mΞ
      ∃ (Q : Measure Λ) (R : Measure Ξ) (Y : ℝ≥0 → Λ → ℝ) (J : ℝ≥0 → Ξ → ℝ)
        (S : LevyKhintchineTriple),
        IsProbabilityMeasure Q ∧ IsProbabilityMeasure R ∧
        IsLevyProcess Y Q ∧ IsLevyProcess J R ∧ (∀ t, Measurable (Y t)) ∧ (∀ t, Measurable (J t)) ∧
        S.levyMeasure=M.ν.restrict (Iio (0:ℝ)) ∧ S.gaussianVariance=M.σ2 ∧
        S.drift=M.γ-(∫ z in Ioi (0:ℝ), (if |z|<1 then z else 0) ∂M.ν) ∧
        (∀ t ξ, charFun (Q.map (Y t)) ξ =
          Complex.exp (((t:ℝ):ℂ)*Kyprianou.Ch01.levyTripleExponent S ξ)) ∧
        P.map (fun ω t => M.X t ω)=
          (Q.prod R).map (fun p : Λ × Ξ => fun t => Y t p.1+J t p.2) ∧
        let τ (ω : Ξ) := firstAbove J 0 ω
        let T (ω : Ξ) : ℝ := (((τ ω).untopD (0:ℝ≥0) : ℝ≥0) : ℝ)
        let L (ω : Ξ) := J ((τ ω).untopD 0) ω
        (∀ᵐ ω ∂ R, τ ω≠⊤ ∧ 0<T ω ∧ 0<L ω ∧
          ∀ t : ℝ≥0, (t:WithTop ℝ≥0)<τ ω → J t ω=0) ∧
        AEMeasurable T R ∧ AEMeasurable L R ∧
        R.map (fun ω => (T ω,L ω)) = (expMeasure (lam univ).toReal).prod ((lam univ)⁻¹ • lam) := by sorry

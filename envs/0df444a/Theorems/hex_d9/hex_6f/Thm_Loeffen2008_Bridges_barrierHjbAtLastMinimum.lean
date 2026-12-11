-- Prove2me | Theorems.hex_d9.hex_6f.Thm_Loeffen2008_Bridges_barrierHjbAtLastMinimum
-- name    : Loeffen2008.Bridges.barrierHjbAtLastMinimum
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:22:58.89683+00:00
-- url     : https://prove2.me/theorems/d96f29b0-7cad-55a3-86b4-f45d732f4a19
-- title:
--   Verification conditions at the last scale-derivative minimizer
-- statement:
--   For the last global minimizer of the scale derivative, the barrier value has smooth fit and satisfies the verification inequalities in the interior, at the barrier, and above it if the assumed exterior generator bound holds.
-- source:
--   Loeffen (2008), Lemma 5; https://arxiv.org/abs/0811.1862

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Bridges.barrierHjbAtLastMinimum {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : (ContDiffOn ℝ 1 W (Ioi 0) ∧
      (¬ X.BoundedVariation → ContDiffOn ℝ 2 W (Ioi 0))))
    : let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
      let a := sSup S
      let v := barrierValue W a
      IsGreatest S a →
      (∀ x : ℝ, a < x → X.GeneratorIntegrable v x ∧ X.generator v x - q*v x ≤ 0) →
      (∀ x ≥ 0, 0 ≤ v x) ∧ ContinuousOn v (Ici 0) ∧ ContDiffOn ℝ 1 v (Ioi 0) ∧
        (¬ X.BoundedVariation → ContDiffOn ℝ 2 v (Ioi 0)) ∧
        ∀ x > 0, X.GeneratorIntegrable v x ∧
          max (X.generator v x - q*v x) (1-deriv v x) ≤ 0 := by sorry

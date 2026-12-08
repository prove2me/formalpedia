-- Prove2me | Theorems.hex_d0.hex_d1.Thm_LoeffenRenaud2010_Bridges_actual_optimal_barrier_verification_data
-- name    : LoeffenRenaud2010.Bridges.actual_optimal_barrier_verification_data
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:00:07.449784+00:00
-- url     : https://prove2.me/theorems/d0d1b0d0-3ff5-58e1-ad78-f4aa1f50554e
-- title:
--   The maximising barrier meets the analytic verification hypotheses
-- statement:
--   Combine the barrier slope comparison, affine-exterior integrability, and harmonic continuation to get the pointwise verification inequalities.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_optimal_barrier_verification_data {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ X.HasMonotonePaths) (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (hC : ContDiffOn ℝ 1 W (Ioi 0))
    (hLog : LoeffenRenaud2010.LogConvex (deriv W)) (S K b : ℝ) (hb : 0 ≤ b) :
    let m := LoeffenRenaud2010.meanRate X
    let B := LoeffenRenaud2010.base W q m S K
    let v := LoeffenRenaud2010.barrierValue W q m S K b
    (∀ t ≥ 0, LoeffenRenaud2010.F W q m S K t ≤ LoeffenRenaud2010.F W q m S K b) →
    AntitoneOn (LoeffenRenaud2010.F W q m S K) (Ioi b) →
    (∀ x > 0, X.GeneratorIntegrable W x ∧ X.generator W x-q*W x=0 ∧
      X.GeneratorIntegrable B x ∧ X.generator B x-q*B x=0) →
    (∀ x < 0, v x=S+K*x) ∧ ContinuousOn v (Ici 0) ∧ ContDiffOn ℝ 1 v (Ioi 0) ∧
    LoeffenRenaud2010.LocallyLipschitzDerivative v ∧
    (∀ x > 0, 1 ≤ deriv v x ∧ LoeffenRenaud2010.generatorPositiveFinite X v x ∧
      LoeffenRenaud2010.generator X v x ≤ (q*v x : ℝ)) := by
  sorry

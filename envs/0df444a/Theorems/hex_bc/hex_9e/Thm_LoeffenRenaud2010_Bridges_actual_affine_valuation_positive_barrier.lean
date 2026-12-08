-- Prove2me | Theorems.hex_bc.hex_9e.Thm_LoeffenRenaud2010_Bridges_actual_affine_valuation_positive_barrier
-- name    : LoeffenRenaud2010.Bridges.actual_affine_valuation_positive_barrier
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T10:19:51.057737+00:00
-- url     : https://prove2.me/theorems/bc9e6923-9eb6-5c31-9c0d-38e31c3d1555
-- title:
--   The actual affine-penalty value below a positive dividend barrier
-- statement:
--   Combine the classical cash value with the joint transform at zero and its right derivative for the original controlled reserve.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_affine_valuation_positive_barrier {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q φ : ℝ) (hq : 0 < q) (hφ : 0 < φ)
    (hr : IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν) (S K b x : ℝ)
    (hb : 0 < b) (hx : 0 ≤ x) (hxb : x ≤ b) (hdb : 0 < deriv W b) :
    LoeffenRenaud2010.admissible X x (barrierStrategy X x b) ∧
      LoeffenRenaud2010.strategyValue X q x S K (barrierStrategy X x b) =
        (LoeffenRenaud2010.barrierValue W q (LoeffenRenaud2010.meanRate X) S K b x : EReal) := by
  sorry

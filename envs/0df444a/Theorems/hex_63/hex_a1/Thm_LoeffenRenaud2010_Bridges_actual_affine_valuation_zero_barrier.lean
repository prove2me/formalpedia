-- Prove2me | Theorems.hex_63.hex_a1.Thm_LoeffenRenaud2010_Bridges_actual_affine_valuation_zero_barrier
-- name    : LoeffenRenaud2010.Bridges.actual_affine_valuation_zero_barrier
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T10:59:02.323779+00:00
-- url     : https://prove2.me/theorems/63a1cf2b-015c-5519-95fd-3d0279176c21
-- title:
--   The exact affine-penalty value at the zero barrier and zero initial reserve
-- statement:
--   Take decreasing positive barriers along a sequence realising the extended right derivative and use actual discounted terminal convergence.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_affine_valuation_zero_barrier {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q φ : ℝ) (hq : 0 < q) (hφ : 0 < φ)
    (hr : IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν) (S K : ℝ)
    (hder : ∀ x : ℝ, 0 < x → 0 < deriv W x)
    (hmon : MonotoneOn (fun x : ℝ => Real.exp (-φ*x) * W x) (Ioi 0)) :
    LoeffenRenaud2010.admissible X 0 (barrierStrategy X 0 0) ∧
    LoeffenRenaud2010.strategyValue X q 0 S K (barrierStrategy X 0 0) =
      (LoeffenRenaud2010.barrierValue W q (LoeffenRenaud2010.meanRate X) S K 0 0 : EReal) := by
  sorry

-- Prove2me | Theorems.hex_cf.hex_c9.Thm_LoeffenRenaud2010_Bridges_actual_affine_barrier_coefficient_upper_semicontinuous
-- name    : LoeffenRenaud2010.Bridges.actual_affine_barrier_coefficient_upper_semicontinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:24:56.413137+00:00
-- url     : https://prove2.me/theorems/cfc92f6b-6391-55ee-969b-2897808a5bd1
-- title:
--   The affine barrier coefficient is upper semicontinuous on the closed half-line
-- statement:
--   On strictly positive reserves the coefficient is an ordinary quotient. At zero, use either a positive extended right derivative limit or a positive right liminf and a nonnegative endpoint numerator.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Semicontinuity.Basic

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_affine_barrier_coefficient_upper_semicontinuous {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q φ : ℝ) (hq : 0 < q) (hφ : 0 < φ)
    (hr : IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ)
    (hc : ConvexOn ℝ (Ici 0) X.ψ) (hz : X.ψ 0 = 0)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hp : ∀ a > 0, 0 < W a) (hDpos : ∀ a > 0, 0 < deriv W a)
    (hlog : ConcaveOn ℝ (Ioi 0) (fun x => Real.log (W x)))
    (hmon : MonotoneOn (fun x : ℝ => Real.exp (-φ*x)*W x) (Ioi 0))
    (m S K : ℝ) (hK : K ≤ 1) :
    UpperSemicontinuousOn (LoeffenRenaud2010.F W q m S K) (Ici 0) := by
  sorry

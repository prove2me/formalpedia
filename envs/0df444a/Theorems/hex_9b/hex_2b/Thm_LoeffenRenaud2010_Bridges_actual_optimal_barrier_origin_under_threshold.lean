-- Prove2me | Theorems.hex_9b.hex_2b.Thm_LoeffenRenaud2010_Bridges_actual_optimal_barrier_origin_under_threshold
-- name    : LoeffenRenaud2010.Bridges.actual_optimal_barrier_origin_under_threshold
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:58:20.349743+00:00
-- url     : https://prove2.me/theorems/9b2b54ec-9168-5669-9622-560c6dbc4c1c
-- title:
--   The optimal barrier candidate dominates liquidation at the origin
-- statement:
--   Use zero scale value in unbounded variation, infinite origin slope for infinite activity in bounded variation, and the explicit threshold for finite activity.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_optimal_barrier_origin_under_threshold {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hlc : LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail X.ν))
    (b : ℝ) (hb : 0 ≤ b)
    (hmax : ∀ t ≥ 0, LoeffenRenaud2010.F W q (LoeffenRenaud2010.meanRate X) S K t ≤
      LoeffenRenaud2010.F W q (LoeffenRenaud2010.meanRate X) S K b)
    (hgood : 0 < X.σ ∨ X.ν (Iio (0 : ℝ)) = ⊤ ∨
      (X.ν (Iio (0 : ℝ)) < ⊤ ∧
        K * (∫ y in Iio (0 : ℝ), -y ∂X.ν) + S*q ≤ X.drift)) :
    S ≤ LoeffenRenaud2010.barrierValue W q (LoeffenRenaud2010.meanRate X) S K b 0 := by
  sorry

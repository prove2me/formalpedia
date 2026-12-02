-- Prove2me | Theorems.hex_4b.hex_30.Thm_AvramDividend_Penalty2015_corollary8_2
-- name    : AvramDividend.Penalty2015.corollary8_2
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:06:23.799304+00:00
-- url     : https://prove2.me/theorems/4b30e9b7-a94a-5d9d-817c-8f3be54936e9
-- title:
--   Corollary 8.2 (Global stochastic verification from local pieces)
-- statement:
--   If the candidate is a local stochastic supersolution on each closed interval of a finite partition, with differentiability at positive junctions in the unbounded-variation case, its globally stopped discounted process is a uniformly integrable supermartingale.
-- source:
--   Avram, Palmowski and Pistorius (2015), DOI 10.1214/14-AAP1038, Corollary 8.2.

import Definitions.hex_7a.hex_8c.Def_AvramDividend_Penalty2015_LocalVerification

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

theorem corollary8_2 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K) (w g : ℝ → ℝ) (hw : IsPenalty L.ν w)
    {n : ℕ} (I : Fin n → Set ℝ) (hI : IsIntervalPartition I)
    (hDiff : ¬ L.BoundedVariation → ∀ y : ℝ, 0 < y →
      (∃ i : Fin n, y ∈ frontier (I i)) → DifferentiableAt ℝ g y)
    (hLocal : ∀ i, IsLocalSupersolution L q K w g (I i)) :
    ∀ x ≥ 0, Supermartingale (localProcess L q x g (Ici 0)) 𝓕 P ∧
      UniformIntegrable (localProcess L q x g (Ici 0)) 1 P := by
  sorry

end AvramDividend.Penalty2015

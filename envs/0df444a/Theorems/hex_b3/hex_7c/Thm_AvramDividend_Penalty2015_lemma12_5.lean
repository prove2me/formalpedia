-- Prove2me | Theorems.hex_b3.hex_7c.Thm_AvramDividend_Penalty2015_lemma12_5
-- name    : AvramDividend.Penalty2015.lemma12_5
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:11:40.987863+00:00
-- url     : https://prove2.me/theorems/b37c56ab-1c8b-50fd-8cfe-454772c81e43
-- title:
--   Lemma 12.5 (Martingale transfer under upper reflection)
-- statement:
--   Suppose the discounted candidate stopped on exit from the reserve interval is a martingale and the candidate is continuous with a finite left derivative at the upper boundary. For the process reflected at that boundary and stopped on ruin, the discounted candidate minus its initial value plus the discounted regulator multiplied by that derivative is a martingale. The plus sign compensates for the regulator being subtracted from the uncontrolled reserve.
-- source:
--   Avram, Palmowski and Pistorius (2015), DOI 10.1214/14-AAP1038, Lemma 12.5 and the convention for reflection in (5.10).

import Definitions.hex_7a.hex_8c.Def_AvramDividend_Penalty2015_LocalVerification

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

theorem lemma12_5 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q a : ℝ) (hq : 0 < q) (ha : 0 < a)
    (g : ℝ → ℝ) (hg : Cadlag g) (hgPenalty : IsPenalty L.ν g)
    (hgCont : ContinuousAt g a) (b : ℝ) (hgLeft : HasDerivWithinAt g b (Iic a) a)
    (hM : ∀ x ∈ Icc 0 a, Martingale (localProcess L q x g (Icc 0 a)) 𝓕 P) :
    ∀ x ∈ Icc 0 a,
      let X := surplus L x
      let D := upperRegulator X a
      let Y := fun t ω => X t ω - D t ω
      let τ := entranceTime Y (Iio 0)
      Martingale (fun t ω =>
        stoppedPayoff q Y g τ t ω - g (Y 0 ω) +
          b * stoppedRegulator q D (fun ξ => min (t : ℝ≥0∞) (τ ξ)) ω) 𝓕 P := by
  sorry

end AvramDividend.Penalty2015

-- Prove2me | Theorems.hex_85.hex_43.Thm_AvramDividend_Penalty2015_lemma8_3
-- name    : AvramDividend.Penalty2015.lemma8_3
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:06:36.036531+00:00
-- url     : https://prove2.me/theorems/85432b9e-ba38-5c1a-9aa8-d4d8eb9a2f59
-- title:
--   Lemma 8.3 (Conditional contribution from shrinking visits)
-- statement:
--   For two adjacent intervals meeting at a differentiable positive boundary, sum the increments of the globally stopped process from each entrance into the inner interval until exit from the outer interval. As the widths shrink along a sequence, the conditional expectation of the increment between the chosen observation times converges almost surely to a nonpositive limit.
-- source:
--   Avram, Palmowski and Pistorius (2015), DOI 10.1214/14-AAP1038, Lemma 8.3.

import Definitions.hex_7a.hex_8c.Def_AvramDividend_Penalty2015_LocalVerification

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

theorem lemma8_3 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (hUV : ¬ L.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w g : ℝ → ℝ) (hw : IsPenalty L.ν w) (hg : IsHJBCandidate L w g)
    (a : ℝ) (ha : 0 < a) (hDiff : DifferentiableAt ℝ g a)
    (hLower : ∀ x ∈ Icc 0 a, Supermartingale (localProcess L q x g (Icc 0 a)) 𝓕 P)
    (hUpper : ∀ x ∈ Ici a, Supermartingale (localProcess L q x g (Ici a)) 𝓕 P)
    (x : ℝ) (hx : 0 ≤ x) (s t : ℝ≥0) (hst : s < t) :
    ∃ ε : ℕ → ℝ, Antitone ε ∧ (∀ n, 0 < ε n ∧ 2 * ε n < a) ∧
      Tendsto ε atTop (𝓝 0) ∧
      ∀ᵐ ω ∂P, ∃ u : ℝ, u ≤ 0 ∧
        Tendsto (fun n =>
          condExp (𝓕 s) P (fun ξ =>
            insideBandIncrements L q x g a (ε n) t ξ -
              insideBandIncrements L q x g a (ε n) s ξ) ω) atTop (𝓝 u) := by
  sorry

end AvramDividend.Penalty2015

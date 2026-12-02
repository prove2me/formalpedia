-- Prove2me | Theorems.hex_7a.hex_75.Thm_AvramDividend_Penalty2015_lemma8_1
-- name    : AvramDividend.Penalty2015.lemma8_1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:06:12.338132+00:00
-- url     : https://prove2.me/theorems/7a75f5a0-a225-56f8-9c75-2da3534b6561
-- title:
--   Lemma 8.1 (Pasting stopped supermartingales)
-- statement:
--   On a finite partition of the nonnegative reserves by closed intervals, suppose the stopped discounted candidate is a supermartingale on every interval. At positive junctions require differentiability when surplus has unbounded variation. The candidate stopped when it leaves the nonnegative half-line is a uniformly integrable supermartingale.
-- source:
--   Avram, Palmowski and Pistorius (2015), DOI 10.1214/14-AAP1038, Lemma 8.1.

import Definitions.hex_7a.hex_8c.Def_AvramDividend_Penalty2015_LocalVerification

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

theorem lemma8_1 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q : ℝ) (hq : 0 < q) (w g : ℝ → ℝ) (hw : IsPenalty L.ν w)
    (hg : IsHJBCandidate L w g) {n : ℕ} (I : Fin n → Set ℝ)
    (hI : IsIntervalPartition I)
    (hDiff : ¬ L.BoundedVariation → ∀ y : ℝ, 0 < y →
      (∃ i : Fin n, y ∈ frontier (I i)) → DifferentiableAt ℝ g y)
    (hLocal : ∀ i : Fin n, ∀ x ∈ I i, Supermartingale (localProcess L q x g (I i)) 𝓕 P) :
    ∀ x ≥ 0, Supermartingale (localProcess L q x g (Ici 0)) 𝓕 P ∧
      UniformIntegrable (localProcess L q x g (Ici 0)) 1 P := by
  sorry

end AvramDividend.Penalty2015

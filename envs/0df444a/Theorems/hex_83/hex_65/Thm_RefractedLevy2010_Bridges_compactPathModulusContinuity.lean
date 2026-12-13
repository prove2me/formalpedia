-- Prove2me | Theorems.hex_83.hex_65.Thm_RefractedLevy2010_Bridges_compactPathModulusContinuity
-- name    : RefractedLevy2010.Bridges.compactPathModulusContinuity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:38:14.045652+00:00
-- url     : https://prove2.me/theorems/836562a4-5711-57e5-8ef2-c5d083c62413
-- title:
--   Uniform path perturbation controls compact modulus
-- statement:
--   Uniform path perturbation controls compact modulus.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.compactPathModulusContinuity {I : Type*} [MetricSpace I] [CompactSpace I] (d : ℝ) :
    let M (f : C(I,ℝ)) := sSup ({0} ∪ {v : ℝ | ∃ s t : I, dist s t ≤ d ∧ v = dist (f s) (f t)})
    LipschitzWith 2 M ∧ (∀ f, 0 ≤ M f) ∧
    (∀ (f : C(I,ℝ)) (e : ℝ), 0 < e → ∃ δ > 0, ∀ s t : I, dist s t ≤ δ → dist (f s) (f t) ≤ e)  := by sorry

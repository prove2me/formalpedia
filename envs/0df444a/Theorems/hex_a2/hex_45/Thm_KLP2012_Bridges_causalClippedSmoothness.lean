-- Prove2me | Theorems.hex_a2.hex_45.Thm_KLP2012_Bridges_causalClippedSmoothness
-- name    : KLP2012.Bridges.causalClippedSmoothness
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:52:29.729863+00:00
-- url     : https://prove2.me/theorems/a2458bb0-dea1-5108-9a3d-ac0e9f24f983
-- title:
--   Regularity of a causal clipped convolution
-- statement:
--   A smooth local driver vanishing at the clipping level gives a continuously differentiable causal convolution; vanishing kernel value at zero gives a continuous second derivative.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem KLP2012.Bridges.causalClippedSmoothness (V f : ℝ → ℝ) (a : ℝ) (ha : 0<a)
    (hV : Monotone V) (hV0 : ∀ x<0,V x=0) (hVn : ∀ x,0≤V x)
    (hVc : ContinuousOn V (Ici 0)) (hf : ContDiffOn ℝ 2 f (Ioi (-a))) (hf0 : f 0=0) :
    let J (x : ℝ) := ∫ y in Ioi (0:ℝ),V y*f (max (x-y) 0)
    ContDiff ℝ 1 J ∧ (V 0=0 → ContDiff ℝ 2 J)  := by sorry

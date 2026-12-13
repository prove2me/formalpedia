-- Prove2me | Theorems.hex_5a.hex_ed.Thm_KLP2012_Bridges_clippedScalePrimitive
-- name    : KLP2012.Bridges.clippedScalePrimitive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:44:35.928022+00:00
-- url     : https://prove2.me/theorems/5aedbada-87ab-582a-b39b-7f6edc29fcde
-- title:
--   A clipped scale primitive is locally Lipschitz with the scale as its derivative on positive arguments
-- statement:
--   A clipped scale primitive is locally Lipschitz with the scale as its derivative on positive arguments.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem KLP2012.Bridges.clippedScalePrimitive (K : ℝ → ℝ) (hm : Monotone K) (hn : ∀ z,0≤K z)
    (hc : ContinuousOn K (Ici 0)) :
    let F (t : ℝ) := ∫ z in (0:ℝ)..(max t 0),K z
    Continuous F ∧ (∀ t≤0,F t=0) ∧
      (∀ R>0,∃ C : ℝ≥0,LipschitzOnWith C F (Iic R)) ∧
      (∀ t>0,HasDerivAt F (K t) t)  := by sorry

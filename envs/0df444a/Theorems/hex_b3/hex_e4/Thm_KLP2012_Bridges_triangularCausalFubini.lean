-- Prove2me | Theorems.hex_b3.hex_e4.Thm_KLP2012_Bridges_triangularCausalFubini
-- name    : KLP2012.Bridges.triangularCausalFubini
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:43:59.298831+00:00
-- url     : https://prove2.me/theorems/b3e4c369-3c77-5661-84df-8b3e3f365845
-- title:
--   Exchange the two integrations over the causal triangle
-- statement:
--   Exchange the two integrations over the causal triangle.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem KLP2012.Bridges.triangularCausalFubini (F J : ℝ → ℝ) (x : ℝ) (hx : 0≤x)
    (hF : Measurable F) (hJ : Measurable J)
    (iF : IntegrableOn F (Ioc 0 x)) (iJ : IntegrableOn J (Ioc 0 x)) :
    (∫ s in Ioc (0:ℝ) x,F s*(∫ t in Ioc (0:ℝ) (x-s),J t)) =
      ∫ t in Ioc (0:ℝ) x,J t*(∫ s in Ioc (0:ℝ) (x-t),F s)  := by sorry

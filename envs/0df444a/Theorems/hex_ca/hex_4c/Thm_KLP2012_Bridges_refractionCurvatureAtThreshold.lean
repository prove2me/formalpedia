-- Prove2me | Theorems.hex_ca.hex_4c.Thm_KLP2012_Bridges_refractionCurvatureAtThreshold
-- name    : KLP2012.Bridges.refractionCurvatureAtThreshold
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:14:09.373997+00:00
-- url     : https://prove2.me/theorems/ca4c5239-f52f-51b9-a836-26053a50de50
-- title:
--   Right boundary slope and curvature at a fitted positive threshold
-- statement:
--   Differentiate the causal primitive representation to the right. The right curvature is the original scale curvature times the explicit normalization factor, and left agreement identifies the fitted derivative as one.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory Set Filter KLP2012 Noba2018.Periodic
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.refractionCurvatureAtThreshold (W V : ℝ → ℝ) (q δ φ b : ℝ) (hb : 0<b)
    (hWC : ContDiffOn ℝ 4 W (Ioi (0:ℝ)))
    (hVm : Measurable V) (hV0 : ∀ t<0,V t=0) (hVp : ∀ t≥0,0≤V t)
    (hVc : ContinuousOn V (Ici 0)) (hVM : MonotoneOn V (Ici 0))
    (hf : deriv W b=hFunction V W q δ φ b) (hh : 0<hFunction V W q δ φ b)
    (hVf : ContDiffOn ℝ 1 (refractionValue V W q δ φ b) (Ioi 0)) :
    let H := hFunction V W q δ φ b
    let v := refractionValue V W q δ φ b
    Tendsto (deriv (deriv v)) (𝓝[>] b)
      (𝓝 (((1+δ*V 0)/H)*deriv (deriv W) b)) ∧
    Tendsto (deriv v) (𝓝[>] b) (𝓝 1)  := by sorry

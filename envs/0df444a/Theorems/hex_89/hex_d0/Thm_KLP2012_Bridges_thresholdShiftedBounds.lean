-- Prove2me | Theorems.hex_89.hex_d0.Thm_KLP2012_Bridges_thresholdShiftedBounds
-- name    : KLP2012.Bridges.thresholdShiftedBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:24:30.549597+00:00
-- url     : https://prove2.me/theorems/89d06d88-e240-5ab2-bb7e-de39b3eae3a3
-- title:
--   The averaged threshold curve is coercive and dominates the scale slope above its minimizer
-- statement:
--   The averaged threshold curve is coercive and dominates the scale slope above its minimizer.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem KLP2012.Bridges.thresholdShiftedBounds (G : ℝ → ℝ) (r a : ℝ) (hr : 0<r) (ha : 0≤a)
    (hG : StrictMonoOn G (Ici a)) (hInf : Tendsto G atTop atTop)
    (hI : IntegrableOn (fun u=>Real.exp (-r*u)*G u) (Ioi 0)) :
    let H (b : ℝ) := r*Real.exp (r*b)*∫ y in Ioi b,Real.exp (-r*y)*G y
    (∀ x≥a, G x < H x) ∧ Tendsto H atTop atTop  := by sorry

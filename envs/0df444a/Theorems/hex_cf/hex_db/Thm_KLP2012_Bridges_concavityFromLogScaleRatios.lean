-- Prove2me | Theorems.hex_cf.hex_db.Thm_KLP2012_Bridges_concavityFromLogScaleRatios
-- name    : KLP2012.Bridges.concavityFromLogScaleRatios
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:44:00.040727+00:00
-- url     : https://prove2.me/theorems/cfdb6c75-9b4d-59bc-a4fd-6036baf02bb4
-- title:
--   Monotonicity of positive scale ratios gives concavity of the log scale
-- statement:
--   Monotonicity of positive scale ratios gives concavity of the log scale.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open Set Filter
open scoped Topology
noncomputable section

theorem KLP2012.Bridges.concavityFromLogScaleRatios (W : ℝ → ℝ) (hp : ∀ x>0,0<W x)
    (hd : ∀ x>0,DifferentiableAt ℝ W x)
    (hRat : ∀ h>0,MonotoneOn (fun x=>W x/W (x+h)) (Ioi 0)) :
    ConcaveOn ℝ (Ioi 0) (fun x=>Real.log (W x))  := by sorry

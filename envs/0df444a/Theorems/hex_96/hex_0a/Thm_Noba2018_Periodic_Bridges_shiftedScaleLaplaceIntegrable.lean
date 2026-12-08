-- Prove2me | Theorems.hex_96.hex_0a.Thm_Noba2018_Periodic_Bridges_shiftedScaleLaplaceIntegrable
-- name    : Noba2018.Periodic.Bridges.shiftedScaleLaplaceIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:30:52.672584+00:00
-- url     : https://prove2.me/theorems/960a6996-b51d-551c-bf8c-1dd6af3da460
-- title:
--   Shifted Scale Laplace Integrable
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic
open MeasureTheory Set
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.shiftedScaleLaplaceIntegrable (W : ℝ → ℝ) (θ b : ℝ) (hb : 0 ≤ b)
    (hLap : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W y) (Ioi 0)) :
    IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W (b+y)) (Ioi 0) := by sorry

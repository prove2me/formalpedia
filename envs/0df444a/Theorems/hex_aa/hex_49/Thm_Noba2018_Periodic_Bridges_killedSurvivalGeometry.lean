-- Prove2me | Theorems.hex_aa.hex_49.Thm_Noba2018_Periodic_Bridges_killedSurvivalGeometry
-- name    : Noba2018.Periodic.Bridges.killedSurvivalGeometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:48:55.154695+00:00
-- url     : https://prove2.me/theorems/aa49c6a0-4750-5494-b029-9d82b9e90d5c
-- title:
--   Killed Survival Geometry
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.Tactic
open MeasureTheory Set AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.killedSurvivalGeometry {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) :
    (∀ w : Ω, Monotone (fun y : ℝ => tauMinus (shifted L.X y) 0 w)) ∧
    (∀ w : Ω, ∀ y > 0, 0 < tauMinus (shifted L.X y) 0 w) ∧
    (∀ w : Ω, ∀ y ≥ 0, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) < tauMinus (shifted L.X y) 0 w → 0 ≤ y+L.X t w) := by sorry

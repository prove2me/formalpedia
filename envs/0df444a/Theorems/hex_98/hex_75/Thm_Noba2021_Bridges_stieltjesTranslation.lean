-- Prove2me | Theorems.hex_98.hex_75.Thm_Noba2021_Bridges_stieltjesTranslation
-- name    : Noba2021.Bridges.stieltjesTranslation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:23:28.279648+00:00
-- url     : https://prove2.me/theorems/98750028-8d74-5e04-8583-30037e19c8ea
-- title:
--   Shifting a Stieltjes cash path translates its measure
-- statement:
--   Check equality on half-open intervals so the anchor atom is included correctly.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.stieltjesTranslation (A : StieltjesFunction ℝ) (s : ℝ) :
    ∃ B : StieltjesFunction ℝ, (∀ t, B t = A (s+t)) ∧
      B.measure = A.measure.map (fun t => t-s) := by sorry

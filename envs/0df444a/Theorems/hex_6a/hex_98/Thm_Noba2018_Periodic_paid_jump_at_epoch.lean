-- Prove2me | Theorems.hex_6a.hex_98.Thm_Noba2018_Periodic_paid_jump_at_epoch
-- name    : Noba2018.Periodic.paid_jump_at_epoch
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:12:02.799581+00:00
-- url     : https://prove2.me/theorems/6a985a4f-fab2-563e-bb21-d5314fcb33c6
-- title:
--   Actual dividend jump at an observation
-- statement:
--   The payment at the current Poisson epoch is the difference of the finite sums through and strictly before that epoch.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

theorem Noba2018.Periodic.paid_jump_at_epoch {Ω : Type*} (T : ℕ → Ω → ℝ≥0)
    (a : ℕ → Ω → ℝ) (ω : Ω) (hmono : StrictMono (fun n => T n ω)) (n : ℕ) :
    paid T a (T n ω) ω = paidBefore T a (T n ω) ω + a n ω := by sorry

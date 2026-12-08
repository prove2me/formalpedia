-- Prove2me | Theorems.hex_5c.hex_74.Thm_Noba2018_Periodic_wbarNonpositive
-- name    : Noba2018.Periodic.wbarNonpositive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:00:44.532129+00:00
-- url     : https://prove2.me/theorems/5c74337f-2792-51ce-b5c0-9fbb82cfc7f7
-- title:
--   wbar Nonpositive
-- statement:
--   wbar Nonpositive for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Noba2018.Periodic
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.wbarNonpositive (V : ℝ → ℝ) (hV : ∀ s < 0, V s = 0) (x : ℝ) (hx : x ≤ 0) :
    Wbar V x = 0 := by sorry

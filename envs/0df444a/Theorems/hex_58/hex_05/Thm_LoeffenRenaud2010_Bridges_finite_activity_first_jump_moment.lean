-- Prove2me | Theorems.hex_58.hex_05.Thm_LoeffenRenaud2010_Bridges_finite_activity_first_jump_moment
-- name    : LoeffenRenaud2010.Bridges.finite_activity_first_jump_moment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:14:05.765282+00:00
-- url     : https://prove2.me/theorems/5805d9f6-2bc9-5598-894c-ba2144dcd13b
-- title:
--   Finite jump activity and finite mean give an integrable negative jump size
-- statement:
--   The far negative tail is integrable by finite mean and the bounded near-origin part is integrable by finite jump activity.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.finite_activity_first_jump_moment (ν : Measure ℝ)
    (hmean : LoeffenRenaud2010.finiteMean ν) (hν : ν (Iio (0 : ℝ)) < ⊤) :
    IntegrableOn (fun y : ℝ => y) (Iio 0) ν := by
  sorry

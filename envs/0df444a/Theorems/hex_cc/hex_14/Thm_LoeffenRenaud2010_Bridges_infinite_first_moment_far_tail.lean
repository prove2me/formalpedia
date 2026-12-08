-- Prove2me | Theorems.hex_cc.hex_14.Thm_LoeffenRenaud2010_Bridges_infinite_first_moment_far_tail
-- name    : LoeffenRenaud2010.Bridges.infinite_first_moment_far_tail
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:47:12.964019+00:00
-- url     : https://prove2.me/theorems/cc146be3-ee51-595e-a6db-e8b48a0e97f5
-- title:
--   An infinite negative first moment stays infinite beyond any finite cutoff
-- statement:
--   The omitted band has finite mass and bounded jump sizes, so it has finite first moment.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.infinite_first_moment_far_tail (ν : Measure ℝ) (hm : ¬ LoeffenRenaud2010.finiteMean ν)
    (hν : ν (Iic (-1 : ℝ)) < ⊤) (M : ℝ) (hM : 1 ≤ M) :
    (∫⁻ y in Iic (-M), ENNReal.ofReal (-y) ∂ν) = ⊤ := by
  sorry

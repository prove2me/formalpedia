-- Prove2me | Theorems.hex_69.hex_28.Thm_RefractedLevy2010_Bridges_stableScaleWExpression
-- name    : RefractedLevy2010.Bridges.stableScaleWExpression
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:10:32.026559+00:00
-- url     : https://prove2.me/theorems/69286d86-6569-57ba-9fc8-8b23a77e1760
-- title:
--   Explicit stable refraction kernel with the correct convolution sign
-- statement:
--   Insert the exact stable scale derivative into the defining convolution and account for its boundary by a null endpoint.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.stableScaleWExpression (α c δ b x : ℝ) (hα : 1 < α) (hc : 0 < c) (hd : δ < c)
    (hb : 0 ≤ b) (hx : 0 ≤ x) :
    c*w (stableScale α c) (stableScale α (c-δ)) δ b x 0 =
      1-mittagLeffler (α-1) (-c*Real.rpow x (α-1)) +
      c*δ*(α-1)/(c-δ) * (∫ y in b..x,
        (if 0 ≤ x-y then
          1-mittagLeffler (α-1) (-(c-δ)*Real.rpow (x-y) (α-1)) else 0) *
          deriv (mittagLeffler (α-1)) (-c*Real.rpow y (α-1)) * Real.rpow y (α-2))  := by sorry

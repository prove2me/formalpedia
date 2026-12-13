-- Prove2me | Theorems.hex_63.hex_e5.Thm_RefractedLevy2010_Bridges_kernelAtUpperThreshold
-- name    : RefractedLevy2010.Bridges.kernelAtUpperThreshold
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:01:31.703251+00:00
-- url     : https://prove2.me/theorems/63e51f8d-5b1e-59bf-b054-c3511bcd54eb
-- title:
--   Refracted kernel reduces to the classical scale at the upper threshold
-- statement:
--   When starting below the upper threshold the reversed convolution has negative scale arguments and is zero.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.kernelAtUpperThreshold (W V : ℝ → ℝ) (δ a x y : ℝ) (hxa : x ≤ a)
    (hV : ∀ t < 0, V t = 0) :
    w W V δ a x y = W (x-y) ∧
    (y < a → kernel W V δ a x y = W (x-y))  := by sorry

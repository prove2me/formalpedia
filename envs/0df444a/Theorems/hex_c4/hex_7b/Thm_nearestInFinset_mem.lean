-- Prove2me | Theorems.hex_c4.hex_7b.Thm_nearestInFinset_mem
-- name    : nearestInFinset_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:51:48.337536+00:00
-- url     : https://prove2.me/theorems/c47b8261-ec0f-5cb9-94a4-c7e18caadd16
-- title:
--   nearest In Finset mem: nearest In Finset mem
-- statement:
--   The nearest point in t is actually in t.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L161-L164
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L161-L164

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]

theorem nearestInFinset_mem (t : Finset A) (ht : t.Nonempty) (x : A) :
    nearestInFinset t ht x ∈ t := by sorry

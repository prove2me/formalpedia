-- Prove2me | Theorems.hex_4d.hex_20.Thm_projectToNet_mem
-- name    : projectToNet_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:51:49.899372+00:00
-- url     : https://prove2.me/theorems/4d202298-985c-5144-ae36-8d85fb2eff87
-- title:
--   project To Net mem: project To Net mem
-- statement:
--   The projection is in the net.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L190-L193
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L190-L193

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]

theorem projectToNet_mem {s : Set A} {D : ℝ} (dn : DyadicNets s D) (k : ℕ)
    (ht : (dn.nets k).Nonempty) (x : A) :
    projectToNet dn k ht x ∈ dn.nets k := by sorry

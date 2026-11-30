-- Prove2me | Theorems.hex_8e.hex_a3.Thm_dist_projectToNet_eq_zero_of_mem
-- name    : dist_projectToNet_eq_zero_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:03:46.564327+00:00
-- url     : https://prove2.me/theorems/8ea3097a-1da4-5f70-8188-abcd0a2016fa
-- title:
--   dist project To Net eq zero of mem: dist project To Net eq zero of mem
-- statement:
--   If x is in the k-th net, distance to projection is 0.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L201-L204
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L201-L204

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]

theorem dist_projectToNet_eq_zero_of_mem {s : Set A} {D : ℝ} (dn : DyadicNets s D) (k : ℕ)
    (ht : (dn.nets k).Nonempty) (x : A) (hx : x ∈ dn.nets k) :
    dist x (projectToNet dn k ht x) = 0 := by sorry

-- Prove2me | Theorems.hex_b6.hex_f8.Thm_RMT_quadraticForm_one_eq_sum_sq
-- name    : RMT.quadraticForm_one_eq_sum_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:29:28.330311+00:00
-- url     : https://prove2.me/theorems/b6f87a99-9782-5e91-b553-b87235b2d663
-- title:
--   RMT: quadratic Form one eq sum sq
-- statement:
--   The RMT construction uses the quadratic Form one eq sum sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1720-L1736
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1720-L1736

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]

theorem RMT.quadraticForm_one_eq_sum_sq {n : ℕ} (x : Fin n → ℝ) :
    HansonWright.quadraticForm (1 : Matrix (Fin n) (Fin n) ℝ) x =
      ∑ i, x i ^ 2 := by sorry

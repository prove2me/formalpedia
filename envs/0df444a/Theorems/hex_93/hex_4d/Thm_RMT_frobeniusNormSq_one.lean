-- Prove2me | Theorems.hex_93.hex_4d.Thm_RMT_frobeniusNormSq_one
-- name    : RMT.frobeniusNormSq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:31:37.860158+00:00
-- url     : https://prove2.me/theorems/934dbfb0-edae-57ac-b351-1cab4872d893
-- title:
--   RMT: frobenius Norm Sq one
-- statement:
--   The RMT construction uses the frobenius Norm Sq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1747-L1763
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1747-L1763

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

theorem RMT.frobeniusNormSq_one {n : ℕ} :
    HansonWright.frobeniusNormSq (1 : Matrix (Fin n) (Fin n) ℝ) = n := by sorry

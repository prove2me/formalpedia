-- Prove2me | Theorems.hex_8b.hex_70.Thm_dyadicScale_succ
-- name    : dyadicScale_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:51:28.483612+00:00
-- url     : https://prove2.me/theorems/8b709f62-9e5c-5324-8126-c455b9182800
-- title:
--   dyadic Scale succ: dyadic Scale succ
-- statement:
--   The dyadic Scale succ construction uses the dyadic Scale succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L44-L47
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L44-L47

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]

theorem dyadicScale_succ (D : ℝ) (k : ℕ) : dyadicScale D (k + 1) = dyadicScale D k / 2 := by sorry

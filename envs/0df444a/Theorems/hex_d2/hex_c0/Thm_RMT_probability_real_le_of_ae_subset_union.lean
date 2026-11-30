-- Prove2me | Theorems.hex_d2.hex_c0.Thm_RMT_probability_real_le_of_ae_subset_union
-- name    : RMT.probability_real_le_of_ae_subset_union
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:39:12.193725+00:00
-- url     : https://prove2.me/theorems/d2c098e6-0873-51bd-89e3-8454ea97ab51
-- title:
--   RMT: probability real le of ae subset union
-- statement:
--   The RMT construction uses the probability real le of ae subset union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L554-L565
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L554-L565

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72

theorem RMT.probability_real_le_of_ae_subset_union {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s u v : Set Ω} {a b : ℝ}
    (hs : ∀ᵐ ω ∂μ, ω ∈ s → ω ∈ u ∪ v)
    (hu : (μ u).toReal ≤ a) (hv : (μ v).toReal ≤ b) :
    (μ s).toReal ≤ a + b := by sorry

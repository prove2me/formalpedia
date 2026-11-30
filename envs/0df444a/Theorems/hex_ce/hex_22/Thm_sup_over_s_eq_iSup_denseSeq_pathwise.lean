-- Prove2me | Theorems.hex_ce.hex_22.Thm_sup_over_s_eq_iSup_denseSeq_pathwise
-- name    : sup_over_s_eq_iSup_denseSeq_pathwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:56:21.873956+00:00
-- url     : https://prove2.me/theorems/ce22cdd2-9a62-5203-9416-f54192e94c50
-- title:
--   sup over s eq i Sup dense Seq pathwise: sup over s eq i Sup dense Seq pathwise
-- statement:
--   Pathwise equality: the supremum over s equals supremum over denseSeq for each ω.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Dudley.lean#L61-L68
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Dudley.lean#L61-L68

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_6b.hex_52.Def_SLT_SeparableSpaceSup
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
set_option autoImplicit false
open Set Metric Real MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators ENNReal
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω]
variable {A : Type v} [PseudoMetricSpace A]
omit [MeasurableSpace Ω]

theorem sup_over_s_eq_iSup_denseSeq_pathwise
    {s : Set A} (hs : TotallyBounded s) (hsne : s.Nonempty)
    {X : A → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun (t : ↥s) => X t.1 ω)) :
    ∀ ω, (⨆ (t : ↥s), X t.1 ω) = ⨆ n : ℕ, X (denseSeqInTB hs hsne n).1 ω := by sorry

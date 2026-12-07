-- Prove2me | Theorems.hex_5d.hex_3d.Thm_GlobalTheory_CxForm_DelForm_coefwise_del_sum_smul
-- name    : GlobalTheory.CxForm.DelForm.coefwise_del_sum_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:22:54.225477+00:00
-- url     : https://prove2.me/theorems/5d3d52e2-832e-5bd4-9164-aa2c62b9fc18
-- title:
--   Del Form: coefwise del sum smul
-- statement:
--   The Del Form construction uses the coefwise del sum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDelOperatorAtSumSmulLeibniz.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDelOperatorAtSumSmulLeibniz.lean#L18-L31

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_54.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelAtEqSumDOne
import Definitions.hex_f7.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDelOperatorAtSumSmulLeibniz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory Filter Topology
open GlobalTheory.HermFrame
open scoped ComplexOrder ContDiff ComplexConjugate
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.DelForm

theorem GlobalTheory.CxForm.DelForm.coefwise_del_sum_smul {n : ℕ} {ι : Type} [Fintype ι] {v : V n} (g : ι → V n → ℂ) (Q : ι → V n → Alt n)
    (hg : ∀ k, DifferentiableAt ℝ (g k) v) (hQ : ∀ k S, DifferentiableAt ℝ (fun w => (bas n).repr (Q k w) S) v)
    (ξ : V n) :
    coefwise (fun f => del f v ξ) (fun w => ∑ k, g k w • Q k w) =
      ∑ k, (del (g k) v ξ • Q k v + g k v • coefwise (fun f => del f v ξ) (Q k)) := by sorry

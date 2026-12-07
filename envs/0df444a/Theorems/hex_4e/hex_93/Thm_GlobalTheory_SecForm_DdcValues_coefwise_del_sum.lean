-- Prove2me | Theorems.hex_4e.hex_93.Thm_GlobalTheory_SecForm_DdcValues_coefwise_del_sum
-- name    : GlobalTheory.SecForm.DdcValues.coefwise_del_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:22:05.931396+00:00
-- url     : https://prove2.me/theorems/4e93c844-5053-5b5b-aebc-96e085c7d82d
-- title:
--   Ddc Values: coefwise del sum
-- statement:
--   The Ddc Values construction uses the coefwise del sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcOfValuesEq.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcOfValuesEq.lean#L17-L30

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcOfValuesEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SecForm GlobalTheory.SecForm.DdcValues
variable {n : ℕ}

theorem GlobalTheory.SecForm.DdcValues.coefwise_del_sum {ι : Type} [Fintype ι] {g : ι → V n → ℂ} (w : ι → Alt n) {β : V n → Alt n} {v : V n}
    (hg : ∀ i, DifferentiableAt ℝ (g i) v) (hβ : ∀ᶠ x in 𝓝 v, β x = ∑ i, g i x • w i) (ξ : V n) :
    coefwise (fun f => del f v ξ) β = ∑ i, del (g i) v ξ • w i := by sorry

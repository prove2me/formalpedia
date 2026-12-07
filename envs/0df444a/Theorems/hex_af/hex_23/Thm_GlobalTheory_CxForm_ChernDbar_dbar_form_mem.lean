-- Prove2me | Theorems.hex_af.hex_23.Thm_GlobalTheory_CxForm_ChernDbar_dbar_form_mem
-- name    : GlobalTheory.CxForm.ChernDbar.dbar_form_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:33:07.496105+00:00
-- url     : https://prove2.me/theorems/af233cbf-a0ae-5289-b534-f1f74e88ab65
-- title:
--   Chern Dbar: dbar form mem
-- statement:
--   The Chern Dbar construction uses the dbar form mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntiholomorphicDbarChernFormOfGramMatrixEqZero.lean#L114-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntiholomorphicDbarChernFormOfGramMatrixEqZero.lean#L114-L140

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_ff.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiholomorphicDbarChernFormOfGramMatrixEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Matrix Filter Topology
open GlobalTheory.HermFrame GlobalTheory.CxForm
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec chernPoly curvPoly)
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.ChernDbar
variable {n : ℕ}

theorem GlobalTheory.CxForm.ChernDbar.dbar_form_mem {v : V n} {θ : Fin n → V n → ℂ} (hθ : ∀ a, ContDiffAt ℝ 2 (θ a) v) :
    (fun x => ∑ a, ∑ b, dbar (θ a) x (coordVec b) • sym (a, b)) ∈ closedRing v := by sorry

-- Prove2me | Theorems.hex_a7.hex_ce.Thm_GlobalTheory_TorsionForm_FlatAcyc_DbarAdjSq_d10_comp_linearMap
-- name    : GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq.d10_comp_linearMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:34:10.747394+00:00
-- url     : https://prove2.me/theorems/a7ce0f47-8aad-4133-bdec-51298d8d8830
-- title:
--   Dbar Adj Sq: d10 comp linear Map
-- statement:
--   The Dbar Adj Sq construction uses the d10 comp linear Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D10ProductRuleSymmetric.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D10ProductRuleSymmetric.lean#L50-L53

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Definitions.hex_2d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10ProductRuleSymmetric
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
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq

theorem GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq.d10_comp_linearMap {g m : ℕ} (L : Ext m →ₗ[ℂ] Ext m) {F : (Fin g → ℂ) → Ext m} {P : Fin g → ℂ}
    (hF : DifferentiableAt ℝ F P) (v : Fin g → ℂ) :
    d10 (fun Q => L (F Q)) P v = L (d10 F P v) := by sorry

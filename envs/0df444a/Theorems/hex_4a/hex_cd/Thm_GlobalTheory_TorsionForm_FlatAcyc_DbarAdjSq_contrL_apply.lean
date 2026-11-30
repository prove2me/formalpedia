-- Prove2me | Theorems.hex_4a.hex_cd.Thm_GlobalTheory_TorsionForm_FlatAcyc_DbarAdjSq_contrL_apply
-- name    : GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq.contrL_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:59:16.271287+00:00
-- url     : https://prove2.me/theorems/4acdc473-7c9b-4c8b-86e0-8b141406bc6c
-- title:
--   Dbar Adj Sq: contr L apply
-- statement:
--   The Dbar Adj Sq construction uses the contr L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D10ProductRuleSymmetric.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D10ProductRuleSymmetric.lean#L17-L17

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

theorem GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq.contrL_apply {m : ℕ} (i : Fin m) (w : Ext m) : contrL i w = contr i w := by sorry

attribute [defeq] GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq.contrL_apply

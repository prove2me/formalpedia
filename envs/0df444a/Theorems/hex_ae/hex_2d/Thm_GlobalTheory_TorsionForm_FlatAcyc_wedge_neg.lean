-- Prove2me | Theorems.hex_ae.hex_2d.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedge_neg
-- name    : GlobalTheory.TorsionForm.FlatAcyc.wedge_neg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:49:47.444932+00:00
-- url     : https://prove2.me/theorems/ae2dbd4a-0744-4b6b-abb6-609e6c815474
-- title:
--   Flat Acyc: wedge neg
-- statement:
--   The Flat Acyc construction uses the wedge neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeContrSelfApply.lean#L87-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeContrSelfApply.lean#L87-L88

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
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
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc

theorem GlobalTheory.TorsionForm.FlatAcyc.wedge_neg {m : ℕ} (i : Fin m) (w : Ext m) : wedge i (-w) = -wedge i w := by sorry

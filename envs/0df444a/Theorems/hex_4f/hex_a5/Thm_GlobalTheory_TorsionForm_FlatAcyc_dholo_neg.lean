-- Prove2me | Theorems.hex_4f.hex_a5.Thm_GlobalTheory_TorsionForm_FlatAcyc_dholo_neg
-- name    : GlobalTheory.TorsionForm.FlatAcyc.dholo_neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:48:31.530607+00:00
-- url     : https://prove2.me/theorems/4fa53cf9-d399-4ee9-8520-70ebaa57b3cf
-- title:
--   Flat Acyc: dholo neg
-- statement:
--   The Flat Acyc construction uses the dholo neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeContrSelfApply.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeContrSelfApply.lean#L83-L85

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

theorem GlobalTheory.TorsionForm.FlatAcyc.dholo_neg {g m : ℕ} (F : (Fin g → ℂ) → Ext m) (z v : Fin g → ℂ) :
    d10 (fun z' => -F z') z v = -d10 F z v := by sorry

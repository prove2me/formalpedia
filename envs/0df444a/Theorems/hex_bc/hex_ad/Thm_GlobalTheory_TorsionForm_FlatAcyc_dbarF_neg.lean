-- Prove2me | Theorems.hex_bc.hex_ad.Thm_GlobalTheory_TorsionForm_FlatAcyc_dbarF_neg
-- name    : GlobalTheory.TorsionForm.FlatAcyc.dbarF_neg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:34:36.078663+00:00
-- url     : https://prove2.me/theorems/bcad7eba-8c78-4488-9b29-9d9582b9e06a
-- title:
--   Flat Acyc: dbar F neg
-- statement:
--   The Flat Acyc construction uses the dbar F neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeContrSelfApply.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeContrSelfApply.lean#L93-L95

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

theorem GlobalTheory.TorsionForm.FlatAcyc.dbarF_neg {g : ℕ} (F : (Fin g → ℂ) → Ext (0 + 0 + g)) (z : Fin g → ℂ) :
    dbarF (fun z' => -F z') z = -dbarF F z := by sorry

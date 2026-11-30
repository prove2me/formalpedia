-- Prove2me | Theorems.hex_a7.hex_38.Thm_GlobalTheory_TorsionForm_FlatAcyc_dzb_bijective
-- name    : GlobalTheory.TorsionForm.FlatAcyc.dzb_bijective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:49:32.997653+00:00
-- url     : https://prove2.me/theorems/a73894af-bb9c-4ce9-a931-aab87559d9f4
-- title:
--   Flat Acyc: dzb bijective
-- statement:
--   The Flat Acyc construction uses the dzb bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeContrSelfApply.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeContrSelfApply.lean#L111-L113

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

theorem GlobalTheory.TorsionForm.FlatAcyc.dzb_bijective {g : ℕ} : Function.Bijective (dzb 0 : Fin g → Fin (0 + 0 + g)) := by sorry

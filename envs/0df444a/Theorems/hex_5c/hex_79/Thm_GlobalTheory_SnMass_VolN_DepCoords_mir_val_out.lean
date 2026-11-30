-- Prove2me | Theorems.hex_5c.hex_79.Thm_GlobalTheory_SnMass_VolN_DepCoords_mir_val_out
-- name    : GlobalTheory.SnMass.VolN.DepCoords.mir_val_out
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T08:12:49.39602+00:00
-- url     : https://prove2.me/theorems/5c799bc5-eb01-4429-908d-99c39aa7e107
-- title:
--   Dep Coords: mir val out
-- statement:
--   The Dep Coords construction uses the mir val out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasFlagDepthAtLeastOfFreeEntriesVanish.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasFlagDepthAtLeastOfFreeEntriesVanish.lean#L18-L21

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_dc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFlagDepthAtLeastOfFreeEntriesVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.QuantumDeterminants GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.DepCoords
variable {k r : ℕ}

theorem GlobalTheory.SnMass.VolN.DepCoords.mir_val_out {i : Fin (2 * r + k + 1)} (h : i.val < r ∨ r + k < i.val) :
    (mir k r i).val = 2 * r + k - i.val := by sorry

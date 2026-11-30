-- Prove2me | Theorems.hex_c1.hex_5a.Thm_GlobalTheory_SnMass_VolN_DepCoords_mir_val_in
-- name    : GlobalTheory.SnMass.VolN.DepCoords.mir_val_in
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T08:46:03.689158+00:00
-- url     : https://prove2.me/theorems/c15a177c-1519-5a64-a969-1c0ca655137e
-- title:
--   Dep Coords: mir val in
-- statement:
--   The Dep Coords construction uses the mir val in property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasFlagDepthAtLeastOfFreeEntriesVanish.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasFlagDepthAtLeastOfFreeEntriesVanish.lean#L23-L25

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

theorem GlobalTheory.SnMass.VolN.DepCoords.mir_val_in {i : Fin (2 * r + k + 1)} (h : ¬ (i.val < r ∨ r + k < i.val)) : mir k r i = i := by sorry

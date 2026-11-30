-- Prove2me | Theorems.hex_49.hex_67.Thm_GlobalTheory_SnMass_VolN_DepCoords_sg_ne_zero
-- name    : GlobalTheory.SnMass.VolN.DepCoords.sg_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:01:04.82875+00:00
-- url     : https://prove2.me/theorems/4967b508-a358-55b2-ba91-a5adc0b07adf
-- title:
--   Dep Coords: sg ne zero
-- statement:
--   The Dep Coords construction uses the sg ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasFlagDepthAtLeastOfFreeEntriesVanish.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasFlagDepthAtLeastOfFreeEntriesVanish.lean#L57-L59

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

theorem GlobalTheory.SnMass.VolN.DepCoords.sg_ne_zero (i : Fin (2 * r + k + 1)) : sg k r i ≠ 0 := by sorry

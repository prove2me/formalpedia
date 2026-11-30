-- Prove2me | Theorems.hex_51.hex_9b.Thm_P2M_GlobalTheory_SnMass_VolN_DepCoords_Hpk_apply__14a05fcb32af
-- name    : P2M_GlobalTheory_SnMass_VolN_DepCoords_Hpk_apply__14a05fcb32af
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:18:23.282257+00:00
-- url     : https://prove2.me/theorems/519b5fa5-0041-461e-a632-ac6eafb5afe3
-- title:
--   P2 M Global Theory Sn Mass Vol N Dep Coords Hpk apply  14a05fcb32af: P2 M Global Theory Sn Mass Vol N Dep Coords Hpk apply  14a05fcb32af
-- statement:
--   The P2 M Global Theory Sn Mass Vol N Dep Coords Hpk apply  14a05fcb32af construction uses the P2 M Global Theory Sn Mass Vol N Dep Coords Hpk apply  14a05fcb32af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasFlagDepthAtLeastOfFreeEntriesVanish.lean#L113-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasFlagDepthAtLeastOfFreeEntriesVanish.lean#L113-L120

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

theorem P2M_GlobalTheory_SnMass_VolN_DepCoords_Hpk_apply__14a05fcb32af (l j : Fin (2 * r + k + 1)) :
    Hpk k r l j = if l = mir k r j then sg k r j else 0 := by sorry

alias «GlobalTheory».«SnMass».«VolN».«DepCoords».«Hpk_apply'» := P2M_GlobalTheory_SnMass_VolN_DepCoords_Hpk_apply__14a05fcb32af

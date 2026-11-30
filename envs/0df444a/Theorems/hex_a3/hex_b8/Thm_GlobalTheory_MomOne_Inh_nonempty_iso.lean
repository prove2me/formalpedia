-- Prove2me | Theorems.hex_a3.hex_b8.Thm_GlobalTheory_MomOne_Inh_nonempty_iso
-- name    : GlobalTheory.MomOne.Inh.nonempty_iso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:53:13.385507+00:00
-- url     : https://prove2.me/theorems/a3b8dc50-2fe1-5884-83b1-6b611ee38b25
-- title:
--   Inh: nonempty iso
-- statement:
--   The Inh construction uses the nonempty iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormNatEqOne.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormNatEqOne.lean#L20-L29

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_49.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormNatEqOne
import Theorems.hex_ec.hex_01.Thm_GlobalTheory_MomOne_Basic_nonempty_iso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Cardinal
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Inh

theorem GlobalTheory.MomOne.Inh.nonempty_iso (p : ℕ) [Fact p.Prime] : Nonempty (ℂ ≃+* ℂ_[p]) := by sorry

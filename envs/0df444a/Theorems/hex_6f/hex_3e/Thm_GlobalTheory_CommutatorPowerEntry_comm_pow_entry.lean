-- Prove2me | Theorems.hex_6f.hex_3e.Thm_GlobalTheory_CommutatorPowerEntry_comm_pow_entry
-- name    : GlobalTheory.CommutatorPowerEntry.comm_pow_entry
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:20:55.3332+00:00
-- url     : https://prove2.me/theorems/6f3e1ca3-8f5d-5c0c-b4d3-fa2803e328ad
-- title:
--   Commutator Power Entry: comm pow entry
-- statement:
--   The Commutator Power Entry construction uses the comm pow entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CommPowEntry.lean#L8-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CommPowEntry.lean#L8-L29

import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_0d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CommPowEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CommutatorPowerEntry
open Finset

theorem GlobalTheory.CommutatorPowerEntry.comm_pow_entry (A : Type) [Ring A] (N : ℕ) (E : Matrix (Fin N) (Fin N) A)
    (h : GlobalTheory.Alc.GlRel E) (k : ℕ) :
    ∀ (a b c d : Fin N), E a b * (E ^ k) c d - (E ^ k) c d * E a b =
      (if b = c then (E ^ k) a d else (0 : A)) - if d = a then (E ^ k) c b else (0 : A) := by sorry

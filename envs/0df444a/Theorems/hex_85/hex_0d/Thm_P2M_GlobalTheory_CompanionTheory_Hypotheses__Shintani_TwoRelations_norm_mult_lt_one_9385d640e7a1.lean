-- Prove2me | Theorems.hex_85.hex_0d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_norm_mult_lt_one_9385d640e7a1
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_norm_mult_lt_one_9385d640e7a1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:09:03.557647+00:00
-- url     : https://prove2.me/theorems/850d06b3-dfae-5bfb-bc44-c708deb4af56
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations norm mult lt one 9385d640e7a1: P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations norm mult lt one 9385d640e7
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations norm mult lt one 9385d640e7a1 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations norm mult lt one 9385d640e7a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaMeromorphicFromTwists.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaMeromorphicFromTwists.lean#L36-L41

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaMeromorphicFromTwists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.TwoRelations
open Filter Topology

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_norm_mult_lt_one_9385d640e7a1 {l : ℕ} (hl : l.Prime) {s : ℂ} (hs : 1 < s.re) : ‖mult l s‖ < 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«TwoRelations».«norm_mult_lt_one» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_norm_mult_lt_one_9385d640e7a1

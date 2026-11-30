-- Prove2me | Theorems.hex_c4.hex_53.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_cast_add_single_one_5e577f10783b
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_cast_add_single_one_5e577f10783b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:48.859129+00:00
-- url     : https://prove2.me/theorems/c4534153-e768-534f-9972-9a1da26dba66
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel cast add single one 5e577f10783b: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel cast add single one 5e577f10783b
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel cast add single one 5e577f10783b construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel cast add single one 5e577f10783b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteDifferenceConeTermEq.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteDifferenceConeTermEq.lean#L14-L21

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_af.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDifferenceConeTermEq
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
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_cast_add_single_one_5e577f10783b {r : ℕ} (m : Fin r → ℕ) (c : Fin r) :
    (fun i => (((m + Pi.single c 1 : Fin r → ℕ) i : ℕ) : ℝ)) =
      (fun i => (m i : ℝ)) + Pi.single c 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«cast_add_single_one» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_cast_add_single_one_5e577f10783b

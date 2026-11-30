-- Prove2me | Theorems.hex_d2.hex_c9.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_summable_DL_dc9011c86b66
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_summable_DL_dc9011c86b66
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:20:23.085533+00:00
-- url     : https://prove2.me/theorems/d2c92827-aeb6-59b2-952f-8d9eeb7a117d
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel summable DL dc9011c86b66: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel summable DL dc9011c86b66
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel summable DL dc9011c86b66 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel summable DL dc9011c86b66 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteDifferenceSummable.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteDifferenceSummable.lean#L18-L26

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_2b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDifferenceSummable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_summable_DL_dc9011c86b66 : ∀ (r : ℕ) (cs : List (Fin r)) (g : (Fin r → ℕ) → ℂ), Summable g →
    Summable (DL cs g) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«summable_DL» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_summable_DL_dc9011c86b66

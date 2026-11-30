-- Prove2me | Theorems.hex_65.hex_85.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_summable_fd_b21684b5de04
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_summable_fd_b21684b5de04
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:07:49.565568+00:00
-- url     : https://prove2.me/theorems/6585224a-c119-59cd-96ce-c02912c91c39
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel summable fd b21684b5de04: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel summable fd b21684b5de04
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel summable fd b21684b5de04 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel summable fd b21684b5de04 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteDifferenceSummable.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteDifferenceSummable.lean#L12-L16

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_summable_fd_b21684b5de04 {r : ℕ} (i : Fin r) (g : (Fin r → ℕ) → ℂ) (hg : Summable g) :
    Summable (fd i g) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«summable_fd» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_summable_fd_b21684b5de04
